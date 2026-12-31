module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.energyDir
public import MatrixChaos.Frozen.Defs.lowerLocalDim
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Spectra.Tilt.ClassTests
import MatrixChaos.Spectra.Tilt.CubeClause
import MatrixChaos.Spectra.Tilt.DimClause
import MatrixChaos.Spectra.Tilt.Directional
import MatrixChaos.Spectra.Tilt.Identification
import MatrixChaos.Spectra.Tilt.Increments
import MatrixChaos.Spectra.Tilt.InverseClause
import MatrixChaos.Spectra.Tilt.MeanLocality
import MatrixChaos.Spectra.Tilt.Restart
import MatrixChaos.Spectra.Tilt.Uniqueness
import MatrixChaos.Spectra.Version.SmoothCont

/-! Lemma 12.5 (`12-spectra.tex:72-81`), the tilted measures, assembled from its clauses, with the
QR Brownian law of Lemma 12.4 as a hypothesis. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

universe uLaw

variable {d : ℕ}

/-- Lemma 12.5 (`12-spectra.tex:72-81`), tilted measures, from the statement of Lemma 12.4. -/
theorem tilt_measures_of_qrLog_brownian (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hv : energyExponent d σS2 β < 2 * d)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) {Θ : Set (Fin d → ℝ)} (hΘ : IsCompact Θ) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    ∀ (hΘD : ∀ θ ∈ Θ, ∃ hθ : θ ∈ sumZero d,
      s * qrRate d hd v hv0 (tiltPoint d hd v θ hθ) < d),
    (∃ C : ℝ, 0 < C ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
        ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (hX : IsSepNoise P X σS2 σΩ2 k₀),
      ∀ (_ : ∀ (hd : 2 ≤ d) (_hS : 0 < σS2) (_hΩ : 0 ≤ σΩ2)
            {φ : EuclideanSpace ℝ (Fin d) → ℝ} (_hk₀ : SatisfiesK2 k₀ 1 φ)
            (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (_hβ : β ≠ 0)
            (_hv : energyExponent d σS2 β < 2 * d)
            {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
            (hE' : IsSmoothContVersion hX β E') (x : EuclideanSpace ℝ (Fin d))
            {Ξ : Matrix (Fin d) (Fin d) ℝ} (hΞ : Ξ ∈ Matrix.orthogonalGroup (Fin d) ℝ),
            let v := energyExponent d σS2 β
            let S : Matrix (Fin d) (Fin d) ℝ :=
              Matrix.of fun i j => spectraK d hd v * (projSumZero d (Pi.single j 1)) i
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
              |L t ω i| ≤ ((d : ℝ) - 1) * Real.log (matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x))),
      ∀ (θ : Fin d → ℝ) (hθmem : θ ∈ Θ)
        (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        ∀ (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ),
        have hθ : θ ∈ sumZero d := (hΘD θ hθmem).choose
        let V := EuclideanSpace ℝ (Fin d)
        let Iθ := qrRate d hd v hv0 (tiltPoint d hd v θ hθ)
        let weights := fun E' (hE' : IsSmoothContVersion hX β E') (t : ℝ≥0) ω x =>
          tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
            (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
        (∀ E' (hE' : IsSmoothContVersion hX β E'),
          let w := weights E' hE'
          ∀ A : Set V, MeasurableSet A → Bornology.IsBounded A →
            ∀ f : V → ℝ, Measurable f → (∀ x, |f x| ≤ A.indicator 1 x) →
              ∀ j : ℕ,
                let g := fun ω x => f x * (w (j + 1 : ℕ) ω x - w j ω x)
                let D := fun ω => |∫ x, g ω x| ^ s
                (∀ᵐ ω ∂P, Integrable (g ω) volume) ∧ Integrable D P ∧
                  ∫⁻ ω, ENNReal.ofReal (D ω) ∂P ≤
                    ENNReal.ofReal (C * (volume A).toReal *
                      Real.exp (-(s - 1) * (d - s * Iθ) * j))) ∧
        (∃ σ : Ω → Measure V, IsTiltLimit hX β hd hv0 θ Ξ σ) ∧
        ∀ σ : Ω → Measure V, IsTiltLimit hX β hd hv0 θ Ξ σ →
          (∀ σ', IsTiltLimit hX β hd hv0 θ Ξ σ' → σ' =ᵐ[P] σ) ∧
          (∀ f : V → ℝ, Measurable f → (∃ c, ∀ x, |f x| ≤ c) →
            Bornology.IsBounded (Function.support f) →
            ∀ E' (hE' : IsSmoothContVersion hX β E'),
              let w := weights E' hE'
              let U := fun (j : ℕ) ω => ∫ x, f x * w j ω x
              let L := fun ω => ∫ x, f x ∂σ ω
              (∀ j : ℕ, MemLp (U j) (ENNReal.ofReal s) P) ∧
              MemLp L (ENNReal.ofReal s) P ∧
              (∀ᵐ ω ∂P, Tendsto (fun j => U j ω) atTop (𝓝 (L ω))) ∧
              Tendsto (fun j => eLpNorm (fun ω => U j ω - L ω) (ENNReal.ofReal s) P)
                atTop (𝓝 0)) ∧
          (∀ A : Set V, MeasurableSet A →
            AEMeasurable (fun ω => σ ω A) P ∧ ∫⁻ ω, σ ω A ∂P = volume A) ∧
          (∀ Ξ' : V → Matrix (Fin d) (Fin d) ℝ, Measurable Ξ' →
            (∀ x, Ξ' x ∈ Matrix.orthogonalGroup (Fin d) ℝ) →
            ∀ A : Set V, MeasurableSet A → (∀ x ∈ A, Ξ' x = Ξ x) →
              ∀ σ' : Ω → Measure V, IsTiltLimit hX β hd hv0 θ Ξ' σ' →
                ∀ᵐ ω ∂P, (σ ω).restrict A = (σ' ω).restrict A) ∧
          (∀ E' (hE' : IsSmoothContVersion hX β E'),
            let w := weights E' hE'
            ∀ n : ℕ,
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
                  ∫⁻ ω in A, σn ω Q ∂P = P A * volume Q) ∧
          (∀ Ξ₀ (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ), (∀ x, Ξ x = Ξ₀) → θ = thetaE d →
            ∀ (ν : Ω → Measure V) (dens : Ω → V → Matrix (Fin d) (Fin d) ℝ)
              (hν : IsEnergyLimit hX β ν dens),
              have hξ₀ : (fun i => Ξ₀ i 0) ⬝ᵥ (fun i => Ξ₀ i 0) = 1 := by
                have h := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hΞ₀
                have h00 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M 0 0) h
                simpa [Matrix.mul_apply, dotProduct] using h00
              ∀ᵐ ω ∂P, σ ω = energyDir (ν ω) (dens ω) (hν.1 ω) (fun i => Ξ₀ i 0) hξ₀) ∧
          (∀ (a : V) (r : ℝ), ∀ (hr : 0 < r), r ≤ 1 →
            let M := fun ω => σ ω (closedCube a r hr) ^ s
            AEMeasurable M P ∧ (∫⁻ ω, M ω ∂P) ≤
              ENNReal.ofReal (C * (r ^ d) ^ s * r ^ (-(s ^ 2 - s) * Iθ))) ∧
          ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω,
            (((d : ℝ) - Iθ : ℝ) : EReal) ≤ lowerLocalDim (σ ω) x) ∧
    ∀ p : ℝ, 0 < p → ∃ Cp : ℝ, 0 < Cp ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
        ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (hX : IsSepNoise P X σS2 σΩ2 k₀),
      ∀ (_ : ∀ (hd : 2 ≤ d) (_hS : 0 < σS2) (_hΩ : 0 ≤ σΩ2)
            {φ : EuclideanSpace ℝ (Fin d) → ℝ} (_hk₀ : SatisfiesK2 k₀ 1 φ)
            (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (_hβ : β ≠ 0)
            (_hv : energyExponent d σS2 β < 2 * d)
            {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
            (hE' : IsSmoothContVersion hX β E') (x : EuclideanSpace ℝ (Fin d))
            {Ξ : Matrix (Fin d) (Fin d) ℝ} (hΞ : Ξ ∈ Matrix.orthogonalGroup (Fin d) ℝ),
            let v := energyExponent d σS2 β
            let S : Matrix (Fin d) (Fin d) ℝ :=
              Matrix.of fun i j => spectraK d hd v * (projSumZero d (Pi.single j 1)) i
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
              |L t ω i| ≤ ((d : ℝ) - 1) * Real.log (matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x))),
      ∀ θ ∈ Θ, ∀ Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
        Measurable Ξ → (∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) →
        ∀ σ : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 θ Ξ σ →
          ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r), r ≤ 3 →
            let M := fun ω => (σ ω (closedCube a r hr) / volume (closedCube a r hr)) ^ (-p)
            AEMeasurable M P ∧ (∫⁻ ω, M ω ∂P) ≤ ENNReal.ofReal (Cp * (1 + r ^ (-Cp))) := by
  intro v hv0 hΘD
  obtain ⟨C₁, hC₁, hinc⟩ :=
    tilt_measures_increments_of_qrLog_brownian.{uLaw} hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD
  obtain ⟨C₂, hC₂, hcube⟩ :=
    tilt_measures_cube_moment_of_qrLog_brownian.{uLaw} hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD
  refine ⟨⟨max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩,
    tilt_measures_inverse_moment_of_qrLog_brownian.{uLaw} hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD⟩
  intro φ hk Ω _ P _ X hX hQR θ hθΘ Ξ hΞm hΞ hθ V Iθ weights
  have H {E'} (hE' : IsSmoothContVersion hX β E') := exists_tiltLimit_tests_of_qrLog_brownian
    hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD φ hk P X hX hQR hE' θ hθΘ hθ
  obtain ⟨E₀, hE₀⟩ := exists_isSmoothContVersion hd hS.le hΩ
    (fun h => hS.ne' (congrArg Prod.fst h)) hk hX β
  refine ⟨?_, (H hE₀ Ξ hΞm hΞ).imp fun _ h => h.1,
    fun σ hσ => ⟨isTiltLimit_ae_unique hσ,
      tilt_measures_tests_of_qrLog_brownian hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD φ hk P X hX hQR
        θ hθΘ Ξ hΞm hΞ σ hσ,
      tilt_measures_mean_of_qrLog_brownian hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD φ hk P X hX hQR
        θ hθΘ Ξ hΞm hΞ σ hσ,
      tilt_measures_locality_of_qrLog_brownian hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD φ hk P X hX hQR
        θ hθΘ Ξ hΞm hΞ σ hσ,
      fun E' hE' => tilt_restart_of_tests (SatisfiesK2.satisfiesK1 hd hk)
        (SatisfiesK2.apply_zero hd hk) hE' hv hσ.choose_spec.choose_spec.choose_spec.2.1
        (H hE') hΞm hΞ hσ,
      tilt_measures_directional_energy hd hS hΩ hk hv0 hσ, fun a r hr hr1 => ?_,
      tilt_measures_localDim_of_qrLog_brownian hd hS hΩ hβ k₀ hv φ hk P X hX hQR θ hθ Ξ σ hσ⟩⟩
  · intro E' hE' w A hA hAb f hf hfA j
    obtain ⟨h₁, h₂, h₃⟩ :=
      hinc φ hk P X hX hQR θ hθΘ Ξ hΞm hΞ E' hE' A hA hAb f hf hfA j
    refine ⟨h₁, h₂, h₃.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    gcongr
    exact le_max_left _ _
  · obtain ⟨h₁, h₂⟩ := hcube φ hk P X hX hQR θ hθΘ Ξ σ hσ a r hr hr1
    refine ⟨h₁, h₂.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    gcongr
    exact le_max_right _ _

end MatrixChaos.Spectra
