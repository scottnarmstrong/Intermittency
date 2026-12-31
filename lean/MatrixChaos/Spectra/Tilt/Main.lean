module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.energyDir
public import MatrixChaos.Frozen.Defs.lowerLocalDim
import MatrixChaos.Spectra.Brownian.Lengths
import MatrixChaos.Spectra.Tilt.Assembly

/-! Lemma 12.5 (`12-spectra.tex:72-81`), the tilted measures. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

universe uLaw

variable {d : ℕ}

/-- Lemma 12.5 (`12-spectra.tex:72-81`), tilted measures. For `1 < s ≤ 2` and a compact set `Θ` of tilts
`θ ∈ 𝔞` with `s I_θ < d`, there is `C`, uniform in the frame field `Ξ` and in `θ ∈ Θ`, such that:
(i) `E |∫ f (w_{j+1} - w_j) dx|^s ≤ C |A| e^{-(s-1)(d - s I_θ) j}` for bounded Borel `A`,
`|f| ≤ 1_A` and integers `j ≥ 0`;
(ii) the tilted measure `σ_{θ,Ξ}` (`IsTiltLimit`) exists; for every bounded Borel `f` with bounded
support `∫ f w_j dx → ∫ f dσ` almost surely and in `L^s(P)`; `E σ(A) = |A|`; `σ_{θ,Ξ} = σ_{θ,Ξ'}`
on a Borel set where `Ξ = Ξ'`; the restart has the rescaled conditional law with rotated frame
and conditional Lebesgue mean; and `σ_{θ_e,Ξ₀} = 𝓜^ξ` for a constant frame `Ξ₀` with first column `ξ`;
(iii) `E σ(Q)^s ≤ C |Q|^s r^{-(s² - s) I_θ}` for a cube `Q` of side `r ≤ 1`, and almost surely
`dim_loc(σ, x) ≥ d - I_θ` at `σ`-almost every `x`;
(iv) for `p > 0` there is `C_p`, uniform in `Ξ` and `θ ∈ Θ`, with
`E (σ(Q)/|Q|)^{-p} ≤ C_p (1 + r^{-C_p})` for a cube `Q` of side `r ∈ (0, 3]`. -/
theorem tilt_measures (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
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
      ∀ θ ∈ Θ, ∀ Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
        Measurable Ξ → (∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) →
        ∀ σ : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 θ Ξ σ →
          ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r), r ≤ 3 →
            let M := fun ω => (σ ω (closedCube a r hr) / volume (closedCube a r hr)) ^ (-p)
            AEMeasurable M P ∧ (∫⁻ ω, M ω ∂P) ≤ ENNReal.ofReal (Cp * (1 + r ^ (-Cp))) := by
  intro v hv0 hΘD
  obtain ⟨⟨C, hC, h⟩, hinv⟩ :=
    Spectra.tilt_measures_of_qrLog_brownian.{uLaw} hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD
  refine ⟨⟨C, hC, fun φ hk Ω _ P _ X hX => h φ hk P X hX qrLog_brownian⟩, fun p hp => ?_⟩
  obtain ⟨Cp, hCp, h⟩ := hinv p hp
  exact ⟨Cp, hCp, fun φ hk Ω _ P _ X hX => h φ hk P X hX qrLog_brownian⟩

end MatrixChaos
