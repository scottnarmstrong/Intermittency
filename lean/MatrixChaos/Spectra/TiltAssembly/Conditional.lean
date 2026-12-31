module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Spectra.Defs
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.energyDir
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.tensorB
public import MatrixChaos.Frozen.openCube_isOpen
import MatrixChaos.Spectra.Moments.Density
import MatrixChaos.Spectra.TiltAssembly.AllTilts
import MatrixChaos.Spectra.TiltAssembly.Domains
import MatrixChaos.Spectra.Version.SmoothCont

/-! # Lemma 12.9 from the inputs (`12-spectra.tex:150–163`)

All tilts at once, from Lemma 12.5 (`hTilt`) and Lemma 12.8 (`hBad`). The hypotheses are the
statements of these lemmas (unused binders are renamed). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

universe uLaw

variable {d : ℕ}

variable {Ω : Type uLaw} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Lemma 12.9 (`12-spectra.tex:150-152`), all tilts at once, from the statements of Lemmas 12.5 and
12.8: for an admissible pair `(μ, 𝒟)`, almost surely, for every `θ ∈ 𝒟` and every open cube `V`,
`dim_H E_μ(α_θ; V) ≥ d - I_θ`. -/
theorem hausdorffDim_exactLevelSet_tilt_of_approvedInputs
    (hTilt : ∀ (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
      (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
      (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hv : energyExponent d σS2 β < 2 * d)
      {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) {Θ : Set (Fin d → ℝ)} (hΘ : IsCompact Θ),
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
              AEMeasurable M P ∧ (∫⁻ ω, M ω ∂P) ≤ ENNReal.ofReal (Cp * (1 + r ^ (-Cp))))
    (hBad : ∀ (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
      (hS : 0 < σS2) (_hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
      (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (_hv : energyExponent d σS2 β < 2 * d)
      {Θ : Set (Fin d → ℝ)} (_hΘ : IsCompact Θ)
      (a₁ : EuclideanSpace ℝ (Fin d)) {r₁ : ℝ} (hr₁ : 0 < r₁) {δ : ℝ} (hδ : 0 < δ),
      haveI : NeZero d := ⟨by omega⟩
      let v := energyExponent d σS2 β
      have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
      (∀ (hΘD : Θ ⊆ traceTiltDomain d hd v hv0), ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
          ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
            (hX : IsSepNoise P X σS2 σΩ2 k₀),
        ∀ θ (hθmem : θ ∈ Θ), ∀ σ : Ω → Measure (EuclideanSpace ℝ (Fin d)),
          IsTiltLimit hX β hd hv0 θ (fun _ => 1) σ →
          ∀ (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
            (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
            (_hν : IsEnergyLimit hX β ν dens),
            ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (hrle : r ≤ 1),
              let μ := ν
              let H := fun ω => ∑' k : Fin d → ℤ,
                {k | gridCube a r hr k ⊆ openCube a₁ r₁ hr₁ ∧
                  IsBadCube (μ ω) (σ ω) (qrLevel d v (tiltPoint d hd v θ (hΘD hθmem).choose))
                    (qrRate d hd v hv0 (tiltPoint d hd v θ (hΘD hθmem).choose)) δ hδ
                      a r hr hrle k}.indicator
                    (fun k => σ ω (gridCube a r hr k)) k
              AEMeasurable H P ∧ (∫⁻ ω, H ω ∂P) ≤ ENNReal.ofReal (C * r ^ c)) ∧
      ∀ Ξ₀ (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ), ∀ (hΘD : Θ ⊆ dirTiltDomain d hd v hv0),
        ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
          ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
            (hX : IsSepNoise P X σS2 σΩ2 k₀),
        ∀ θ (hθmem : θ ∈ Θ), ∀ σ : Ω → Measure (EuclideanSpace ℝ (Fin d)),
          IsTiltLimit hX β hd hv0 θ (fun _ => Ξ₀) σ →
          ∀ (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
            (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
            (hν : IsEnergyLimit hX β ν dens),
            ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (hrle : r ≤ 1),
              have hξ₀ : (fun i => Ξ₀ i 0) ⬝ᵥ (fun i => Ξ₀ i 0) = 1 := by
                have h := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hΞ₀
                have h00 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M 0 0) h
                simpa [Matrix.mul_apply, dotProduct] using h00
              let μ := fun ω => energyDir (ν ω) (dens ω) (hν.1 ω) (fun i => Ξ₀ i 0) hξ₀
              let H := fun ω => ∑' k : Fin d → ℤ,
                {k | gridCube a r hr k ⊆ openCube a₁ r₁ hr₁ ∧
                  IsBadCube (μ ω) (σ ω) (qrLevel d v (tiltPoint d hd v θ (hΘD hθmem).1))
                    (qrRate d hd v hv0 (tiltPoint d hd v θ (hΘD hθmem).1)) δ hδ
                      a r hr hrle k}.indicator
                    (fun k => σ ω (gridCube a r hr k)) k
              AEMeasurable H P ∧ (∫⁻ ω, H ω ∂P) ≤ ENNReal.ofReal (C * r ^ c))
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    (∀ᵐ ω ∂P, ∀ θ (hθmem : θ ∈ traceTiltDomain d hd v hv0),
      ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r),
      (((d : ℝ) - qrRate d hd v hv0 (tiltPoint d hd v θ hθmem.choose) : ℝ) : EReal) ≤
        hausdorffDim (exactLevelSet (ν ω) (qrLevel d v (tiltPoint d hd v θ hθmem.choose))
          (openCube a r hr) (openCube_isOpen a r hr))) ∧
    ∀ (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1),
      ∀ᵐ ω ∂P, ∀ θ (hθmem : θ ∈ dirTiltDomain d hd v hv0),
      ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r),
        (((d : ℝ) - qrRate d hd v hv0 (tiltPoint d hd v θ hθmem.1) : ℝ) : EReal) ≤
          hausdorffDim (exactLevelSet (energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ)
            (qrLevel d v (tiltPoint d hd v θ hθmem.1))
              (openCube a r hr) (openCube_isOpen a r hr)) := by
  have : NeZero d := ⟨by omega⟩
  intro v hv0
  obtain ⟨E', hE'⟩ := exists_isSmoothContVersion hd hS.le hΩ
    (fun h => hS.ne' (congrArg Prod.fst h)) hk₀ hX β
  have key (Ξ₀ : Matrix (Fin d) (Fin d) ℝ) (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
      {K : Set (Fin d → ℝ)} (hK : IsCompact K) (s : ℝ) (hs1 : 1 < s) (hs2 : s ≤ 2)
      (hKD : ∀ θ ∈ K, ∃ hθ : θ ∈ sumZero d,
        s * qrRate d hd v hv0 (tiltPoint d hd v θ hθ) < d) :
      ∃ σ : (Fin d → ℝ) → Ω → Measure (EuclideanSpace ℝ (Fin d)),
        (∀ θ ∈ K, IsTiltLimit hX β hd hv0 θ (fun _ => Ξ₀) (σ θ)) ∧
        (∀ θ ∈ K, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q →
          Bornology.IsBounded Q → ∀ᵐ ω ∂P, Tendsto (fun j : ℕ =>
            (Spectra.complexTiltMass hd hE' hΞ₀ Q j ω (fun i => (θ i : ℂ))).re) atTop
              (𝓝 (σ θ ω Q).toReal)) ∧
        (∀ θ ∈ K, ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
          AEMeasurable (fun ω => σ θ ω A) P ∧ ∫⁻ ω, σ θ ω A ∂P = volume A) ∧
        ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r), r ≤ 1 →
          ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ θ ∈ K, (∫⁻ ω, (σ θ ω (closedCube a r hr) /
            volume (closedCube a r hr)) ^ (-(2 * d + 3 : ℝ)) ∂P) ≤ M := by
    classical
    obtain ⟨⟨C, -, H⟩, Hinv⟩ := hTilt hd hS hΩ hβ k₀ hv hs1 hs2 hK hKD
    have H' (θ : Fin d → ℝ) (hθ : θ ∈ K) := H φ hk₀ P X hX θ hθ (fun _ => Ξ₀) measurable_const
      (fun _ => hΞ₀)
    have hex (θ : Fin d → ℝ) : ∃ σ : Ω → Measure (EuclideanSpace ℝ (Fin d)),
        θ ∈ K → IsTiltLimit hX β hd hv0 θ (fun _ => Ξ₀) σ := by
      by_cases hθ : θ ∈ K
      · obtain ⟨σ, hσ⟩ := (H' θ hθ).2.1
        exact ⟨σ, fun _ => hσ⟩
      · exact ⟨fun _ => 0, fun h => absurd h hθ⟩
    choose σ hσ using hex
    refine ⟨σ, hσ, fun θ hθ Q hQ hQb => ?_, fun θ hθ => ((H' θ hθ).2.2 (σ θ) (hσ θ hθ)).2.2.1, ?_⟩
    · have hQs : Bornology.IsBounded (Function.support (Q.indicator fun _ => (1 : ℝ))) :=
        hQb.subset Set.support_indicator_subset
      have h := ((H' θ hθ).2.2 (σ θ) (hσ θ hθ)).2.1 (Q.indicator fun _ => (1 : ℝ))
        (measurable_const.indicator hQ) ⟨1, fun x => by
          by_cases hx : x ∈ Q <;> simp [hx]⟩ hQs E' hE'
      filter_upwards [h.2.2.1] with ω hω
      exact Spectra.tendsto_complexTiltMass_of_indicator hd hv0 hE' hΞ₀ hQ (hKD θ hθ).choose hω
    · intro a r hr hr1
      obtain ⟨Cp, -, h⟩ := Hinv (2 * d + 3) (by positivity)
      exact ⟨_, ENNReal.ofReal_lt_top, fun θ hθ => (h φ hk₀ P X hX θ hθ (fun _ => Ξ₀)
        measurable_const (fun _ => hΞ₀) (σ θ) (hσ θ hθ) a r hr (by linarith)).2⟩
  refine ⟨?_, fun ξ hξ => ?_⟩
  · obtain ⟨K, hK, hcov⟩ := Spectra.exists_exhaustion_traceTiltDomain hd hv0
    have h := Spectra.ae_hausdorffDim_exactLevelSet_tilt_iUnion hd hS hΩ hβ hk₀ hv hv0 hE'
      (Submonoid.one_mem _) (μ := ν) (fun n => (hK n).1) (fun n => (hK n).2.1)
      (fun n => (hK n).2.2.2) (fun n => key 1 (Submonoid.one_mem _) (hK n).1)
      fun n σ hσ a r hr δ hδ => by
        obtain ⟨C, c, hC, hc, h⟩ := (hBad hd hS hΩ hβ k₀ hv (hK n).1
          (a - WithLp.toLp 2 (fun _ : Fin d => r)) (show 0 < 3 * r by positivity) hδ).1
            (hK n).2.2.1
        exact ⟨C, c, hC, hc, fun θ hθ u hu hu1 =>
          h φ hk₀ P X hX θ hθ (σ θ) (hσ θ hθ) ν dens hν a u hu hu1⟩
    filter_upwards [h] with ω hω θ hθ a r hr
    exact hω θ (hcov hθ) a r hr
  · obtain ⟨Ξ₀, hΞ₀, rfl⟩ := Spectra.exists_orthogonal_first_column hξ
    obtain ⟨K, hK, hcov⟩ := Spectra.exists_exhaustion_dirTiltDomain hd hv0
    have h := Spectra.ae_hausdorffDim_exactLevelSet_tilt_iUnion hd hS hΩ hβ hk₀ hv hv0 hE' hΞ₀
      (μ := fun ω => energyDir (ν ω) (dens ω) (hν.1 ω) (fun i => Ξ₀ i 0) hξ)
      (fun n => (hK n).1) (fun n => (hK n).2.1)
      (fun n => (hK n).2.2.2) (fun n => key Ξ₀ hΞ₀ (hK n).1)
      fun n σ hσ a r hr δ hδ => by
        obtain ⟨C, c, hC, hc, h⟩ := (hBad hd hS hΩ hβ k₀ hv (hK n).1
          (a - WithLp.toLp 2 (fun _ : Fin d => r)) (show 0 < 3 * r by positivity) hδ).2 Ξ₀ hΞ₀
            (hK n).2.2.1
        exact ⟨C, c, hC, hc, fun θ hθ u hu hu1 =>
          h φ hk₀ P X hX θ hθ (σ θ) (hσ θ hθ) ν dens hν a u hu hu1⟩
    filter_upwards [h] with ω hω θ hθ a r hr
    exact hω θ (hcov hθ) a r hr

end MatrixChaos
