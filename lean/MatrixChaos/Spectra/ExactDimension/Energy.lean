module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.upperDimP
public import MatrixChaos.Frozen.Defs.energyDir
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Spectra.ExactDimension.BadCellLimit
import MatrixChaos.Spectra.ExactDimension.Restriction
import MatrixChaos.Spectra.Moments.Density
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Variational.Direction

/-! # Exact dimensionality of the energy limit (Theorem 4.11)

The three premises of the internal theorem are the statements of Lemmas 12.5, 12.8 and 12.2, in that
order; the dimensions of the restrictions also use Lemma 12.1. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

universe uLaw
variable {d : ℕ}

private theorem energy_tilt_in_dirDomain [NeZero d] (hd : 2 ≤ d) {v : ℝ}
    (hv : 0 < v) (hvD : v < 2 * d) (hθ : thetaE d ∈ sumZero d) :
    thetaE d ∈ dirTiltDomain d hd v hv := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk : 0 < spectraK d hd v := by
    unfold spectraK
    exact div_pos (mul_pos (by linarith) hv) (mul_pos (by norm_num) (by linarith))
  refine ⟨hθ, 1, ?_, ?_, one_smul _ _ |>.symm⟩
  · have hi : 0 ≤ 1 / spectraK d hd v := by positivity
    linarith
  · norm_num
    linarith

/-- Theorem 4.11 from the tilt-measure, bad-cell and matrix dimension inputs. -/
theorem isExactDimensional_energyLimit_of_approvedInputs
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
                  (qrRate d hd v hv0 (tiltPoint d hd v θ (hΘD hθmem).choose)) δ hδ a r hr hrle k}.indicator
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
                  (qrRate d hd v hv0 (tiltPoint d hd v θ (hΘD hθmem).1)) δ hδ a r hr hrle k}.indicator
                  (fun k => σ ω (gridCube a r hr k)) k
            AEMeasurable H P ∧ (∫⁻ ω, H ω ∂P) ≤ ENNReal.ofReal (C * r ^ c))
    (hDirDim : ∀ {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (h𝓜 : IsSymPosRadon ν dens),
    (∃ G : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet G ∧ ν Gᶜ = 0 ∧
      ∀ (e : Fin d → ℝ) (he : e ⬝ᵥ e = 1), ∀ᵐ x ∂(energyDir ν dens h𝓜 e he), x ∈ G →
        lowerLocalDim (energyDir ν dens h𝓜 e he) x = lowerLocalDim ν x ∧
        upperLocalDim (energyDir ν dens h𝓜 e he) x = upperLocalDim ν x) ∧
    ∀ (b : Fin d → Fin d → ℝ), ∀ (hb : ∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0),
      ∀ s : ℝ, (∀ i, IsExactDimensional (energyDir ν dens h𝓜 (b i) (by simpa using hb i i)) s) →
        IsExactDimensional ν s ∧
        ∀ (e : Fin d → ℝ) (he : e ⬝ᵥ e = 1), IsExactDimensional (energyDir ν dens h𝓜 e he) s)
    (hd : 2 ≤ d) :
    (∀ {Ω : Type uLaw} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
       {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
       {σS2 σΩ2 : ℝ} (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
       {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}, SatisfiesK2 k₀ 1 φ →
       ∀ (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}, β ≠ 0 →
       energyExponent d σS2 β < 2 * d →
       ∀ {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
         {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ},
         ∀ (hν : IsEnergyLimit hX β ν dens),
        ∀ᵐ ω ∂P,
          IsExactDimensional (ν ω) (d - energyExponent d σS2 β / 2) ∧
          (∀ (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1),
            IsExactDimensional (energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ) (d - energyExponent d σS2 β / 2)) ∧
          ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
            ∀ (hAb : Bornology.IsBounded A) (hApos : 0 < ν ω A),
            let μA := (ν ω).restrict A
            haveI : IsLocallyFiniteMeasure (ν ω) := (hν.1 ω).locallyFinite
            haveI : IsFiniteMeasure μA := isFiniteMeasure_restrict.2 hAb.measure_lt_top.ne
            have hμA : μA ≠ 0 := by
              intro hzero
              have hmass : μA univ = ν ω A := by simp [μA]
              exact hApos.ne (by simpa [hzero] using hmass)
            lowerDimH μA hμA = ((d - energyExponent d σS2 β / 2 : ℝ) : EReal) ∧
            upperDimH μA hμA = ((d - energyExponent d σS2 β / 2 : ℝ) : EReal) ∧
            lowerDimP μA hμA = ((d - energyExponent d σS2 β / 2 : ℝ) : EReal) ∧
            upperDimP μA hμA = ((d - energyExponent d σS2 β / 2 : ℝ) : EReal)) ∧
    ∀ {γ : ℝ}, 0 < γ → γ < d * (d + 2) / 2 → ∀ {β : ℝ}, β ^ 2 = γ →
      0 < energyExponent d (1 / 2) β ∧ energyExponent d (1 / 2) β < 2 * d ∧
        (d : ℝ) - energyExponent d (1 / 2) β / 2 = d - 2 * γ / (d + 2) := by
  classical
  constructor
  · intro Ω _ P _ X σS2 σΩ2 hS hΩ k₀ φ hk hX β hβ hv ν dens hν
    have : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    have hsDim : 0 < (d : ℝ) - v / 2 := by linarith
    have hθ : thetaE d ∈ sumZero d := Spectra.thetaE_mem_sumZero
    have hrate := Spectra.qrRate_thetaE hd hv0
    have hlevel : qrLevel d v (tiltPoint d hd v (thetaE d) hθ) = d - v / 2 := by
      have h := Spectra.tiltPoint_thetaE_level hd v 1
      simp only [tiltPoint, one_smul, mul_one] at h ⊢
      linarith
    let Θ : Set (Fin d → ℝ) := {thetaE d}
    have hΘ : IsCompact Θ := isCompact_singleton
    have hΘD : Θ ⊆ dirTiltDomain d hd v hv0 := by
      intro θ hmem
      rw [mem_singleton_iff.1 hmem]
      exact energy_tilt_in_dirDomain hd hv0 hv hθ
    have hsub : 1 < (d : ℝ) / (v / 2) := (lt_div_iff₀ (by positivity)).2 (by linarith)
    obtain ⟨s, hs1, hs⟩ := exists_between (lt_min (by norm_num : (1 : ℝ) < 2) hsub)
    have hs2 : s ≤ 2 := hs.le.trans (min_le_left _ _)
    have hsrate : s * (v / 2) < d :=
      (lt_div_iff₀ (by positivity)).1 (hs.trans_le (min_le_right _ _))
    have hΘrate : ∀ θ ∈ Θ, ∃ hθ' : θ ∈ sumZero d,
        s * qrRate d hd v hv0 (tiltPoint d hd v θ hθ') < d := by
      intro θ hmem
      rw [mem_singleton_iff.1 hmem]
      exact ⟨hθ, by simpa only [hrate] using hsrate⟩
    obtain ⟨_, _, htilt⟩ := (hTilt hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘrate).1
    let b (i : Fin d) : Fin d → ℝ := Pi.single i 1
    have hb (i j : Fin d) : b i ⬝ᵥ b j = if i = j then 1 else 0 := by
      simp [b, Pi.single_apply, eq_comm]
    have hdir (i : Fin d) : ∀ᵐ ω ∂P,
        IsExactDimensional (energyDir (ν ω) (dens ω) (hν.1 ω) (b i)
          (by simpa using hb i i)) (d - v / 2) := by
      obtain ⟨Ξ₀, hΞ₀, hcol⟩ :=
        Spectra.exists_orthogonal_first_column (ξ := Pi.single i 1) (by simp)
      have hξ : (fun j => Ξ₀ j 0) ⬝ᵥ (fun j => Ξ₀ j 0) = 1 := by
        rw [hcol]
        simp
      let μ ω := energyDir (ν ω) (dens ω) (hν.1 ω) (fun j => Ξ₀ j 0) hξ
      obtain ⟨_, ⟨σ, hσ⟩, hσall⟩ :=
        htilt φ hk P X hX (thetaE d) rfl (fun _ => Ξ₀) measurable_const (fun _ => hΞ₀)
      have hident : σ =ᵐ[P] μ :=
        (hσall σ hσ).2.2.2.2.2.1 Ξ₀ hΞ₀ (fun _ => rfl) rfl ν dens hν
      have hgood := ae_localDims_of_badCells (P := P) (μ := μ) (σ := σ) (I := v / 2)
        (by omega) hsDim (by
          intro a δ hδ
          obtain ⟨C', c, hC', hc, hbound⟩ :=
            (hBad hd hS hΩ hβ k₀ hv hΘ
              (a - WithLp.toLp 2 (fun _ : Fin d => 1)) (by norm_num : 0 < 3 * (1 : ℝ)) hδ).2
              Ξ₀ hΞ₀ hΘD
          refine ⟨C', c, hC', hc, fun n => ?_⟩
          have hr : 0 < (1 / 3 ^ n : ℝ) := by positivity
          have hrle : (1 / 3 ^ n : ℝ) ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
          have hlevel' : qrLevel d (energyExponent d σS2 β)
              (tiltPoint d hd (energyExponent d σS2 β) (thetaE d) (hΘD rfl).1) = d - v / 2 :=
            hlevel
          have hrate' : qrRate d hd (energyExponent d σS2 β) hv0
              (tiltPoint d hd (energyExponent d σS2 β) (thetaE d) (hΘD rfl).1) = v / 2 :=
            hrate
          simpa only [hlevel', hrate', tripleCube, μ] using
            hbound φ hk P X hX (thetaE d) rfl σ hσ ν dens hν a (1 / 3 ^ n) hr hrle)
      filter_upwards [hident, hgood] with ω hw hdims
      rw [hw] at hdims
      simpa only [IsExactDimensional, b, μ, hcol] using hdims
    filter_upwards [ae_all_iff.2 hdir] with ω hω
    obtain ⟨htrace, hdirections⟩ := (hDirDim (hν.1 ω)).2 b hb (d - v / 2) hω
    refine ⟨htrace, hdirections, ?_⟩
    intro A hA hAb hApos
    have : IsLocallyFiniteMeasure (ν ω) := (hν.1 ω).locallyFinite
    have : IsFiniteMeasure ((ν ω).restrict A) := isFiniteMeasure_restrict.2 hAb.measure_lt_top.ne
    have hμA : (ν ω).restrict A ≠ 0 := by
      intro hzero
      have hmass : ((ν ω).restrict A) univ = ν ω A := by simp
      exact hApos.ne (by simpa [hzero] using hmass)
    exact (htrace.restrict hA).measureDimensions hμA hsDim.le
  · intro γ hγ hγD β hβ
    have he : energyExponent d (1 / 2) β = 4 * γ / (d + 2) := by
      unfold energyExponent tensorB
      rw [hβ]
      ring
    have hd2 : (0 : ℝ) < d + 2 := by positivity
    rw [he]
    refine ⟨by positivity, (div_lt_iff₀ hd2).2 ?_, by ring⟩
    linarith

end MatrixChaos
