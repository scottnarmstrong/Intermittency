module

public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.energyDir
public import MatrixChaos.Spectra.Flow
import MatrixChaos.Common.Direction.EnergyDir
import MatrixChaos.Spectra.BadCells.Domain
import MatrixChaos.Spectra.BadCells.Sum
import MatrixChaos.Spectra.Coordinates
import MatrixChaos.Spectra.Moments.Density
import MatrixChaos.Spectra.Tilt.Directional
import MatrixChaos.Spectra.Variational.Direction

/-! # Lemma 12.8 (`12-spectra.tex:130-143`): bad cells

For the trace, `tr 𝓜_∞` is the sum of the energies in the coordinate directions; the frame of the
`i`-th direction has the `i`-th coordinate vector as first column. For one direction `μ` is a single
energy. In both cases the energy in the direction of the first column of a constant
frame is the tilted measure for `θ_e`, so the bound for a grid applies. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

universe uLaw

variable {d : ℕ}

/-- Constant frames with the coordinate vectors as first columns; the first frame is `Id`. -/
private theorem exists_coordFrame [NeZero d] : ∃ F : Fin d → Matrix (Fin d) (Fin d) ℝ, F 0 = 1 ∧
    (∀ i, F i ∈ orthogonalGroup (Fin d) ℝ) ∧ ∀ i, (fun k => F i k 0) = Pi.single i 1 := by
  choose F hF hFc using fun i : Fin d =>
    Spectra.exists_orthogonal_first_column (ξ := Pi.single i 1) (by simp)
  refine ⟨Function.update F 0 1, Function.update_self .., fun i => ?_, fun i => ?_⟩ <;>
    rcases eq_or_ne i 0 with rfl | h
  · simpa only [Function.update_self] using one_mem _
  · simpa only [Function.update_of_ne h] using hF i
  · ext k
    simp [Matrix.one_apply, Pi.single_apply]
  · simpa only [Function.update_of_ne h] using hFc i

private theorem trace_domain_comparison [NeZero d] (hd : 2 ≤ d) (θ : Fin d → ℝ) {z : Fin d → ℝ}
    (hz : Antitone z) :
    topSum 1 (by omega) z - prefixSum 1 (by omega) z ≤ 1 ∧
      (∀ L ∈ sumZero d, ∀ L' ∈ sumZero d, ∀ κ : ℝ,
        (∀ (m : ℕ) (hm : m ≤ d), topSum m hm z - prefixSum m hm z ≤ 1 →
          |prefixSum m hm L - prefixSum m hm L'| ≤ κ) →
        |θ ⬝ᵥ (L - L')| ≤ (2 * ∑ i, |θ i|) * κ) ∧
      topSum 1 (by omega) z ≤ z 0 := by
  have h (m : ℕ) (hm : m ≤ d) : topSum m hm z - prefixSum m hm z ≤ 1 :=
    (sub_nonpos.2 (Spectra.topSum_le_prefixSum hz hm)).trans zero_le_one
  refine ⟨h 1 _, fun L _ L' _ κ hκ =>
    Spectra.abs_dotProduct_sub_le_of_prefixSum θ L L' fun m hm => hκ m hm (h m hm), ?_⟩
  exact (Spectra.topSum_le_prefixSum hz _).trans_eq (Spectra.prefixSum_one _ z)

/-- Lemma 12.8 (`12-spectra.tex:130-132`), bad cells. For an admissible pair `(μ, 𝒟)`, a compact
`Θ ⊆ 𝒟`, a bounded open cube `U₁` and `δ > 0` there are `C, c > 0` such that `E Σ_Q σ_θ(Q) ≤ C r^c`
for every `θ ∈ Θ` and every grid of side `r ≤ 1`, the sum over its `(θ, δ)`-bad cubes `Q ⊆ U₁`. The
first conjunct is the pair `(tr 𝓜_∞, 𝒟_tr)` with the frame `Id`, the second the pair
`(ξ · 𝓜_∞ ξ, 𝒟_ξ)` with a constant frame `Ξ₀` of first column `ξ`. -/
theorem badCells (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hv : energyExponent d σS2 β < 2 * d)
    {Θ : Set (Fin d → ℝ)} (hΘ : IsCompact Θ)
    (a₁ : EuclideanSpace ℝ (Fin d)) {r₁ : ℝ} (hr₁ : 0 < r₁) {δ : ℝ} (hδ : 0 < δ) :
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
            AEMeasurable H P ∧ (∫⁻ ω, H ω ∂P) ≤ ENNReal.ofReal (C * r ^ c) := by
  let _ : NeZero d := ⟨by omega⟩
  intro v hv0
  constructor
  · intro hΘD
    obtain ⟨F, hF0, hF, hFc⟩ := exists_coordFrame (d := d)
    obtain ⟨C, c, hC, hc, h⟩ := Spectra.exists_lintegral_badGrid_le.{uLaw} hd hS hΩ hβ k₀ hv0 hv
      hF (0 : Fin d) hΘ
      (fun θ hθ => ⟨(hΘD hθ).choose, (hΘD hθ).choose_spec.2⟩)
      (fun θ hθ _ => by
        obtain ⟨h₁, h₂, h₃⟩ := trace_domain_comparison hd θ (hΘD hθ).choose_spec.1.1
        exact ⟨h₁, h₂, fun _ _ => h₃⟩) a₁ hr₁ hδ
    refine ⟨C, c, hC, hc, ?_⟩
    intro φ hk Ω _ P _ X hX θ hθ σ hσ ν dens hν a r hr hrle
    refine h φ hk P X hX θ hθ (hΘD hθ).choose σ (by rwa [hF0]) ν ?_ a r hr hrle
    intro τ hτ
    filter_upwards [ae_all_iff.2 fun i => Spectra.tilt_measures_directional_energy hd hS hΩ hk hv0
      (hτ i) (F i) (hF i) (fun _ => rfl) rfl ν dens hν] with ω hω
    rw [funext hω]
    exact Direction.trace_eq_sum_energyDir (hν.1 ω) (fun i k => F i k 0) fun i j => by
      rw [hFc, hFc]
      simp [Pi.single_apply, eq_comm]
  · intro Ξ₀ hΞ₀ hΘD
    obtain ⟨C, c, hC, hc, h⟩ := Spectra.exists_lintegral_badGrid_le.{uLaw} hd hS hΩ hβ k₀ hv0 hv
      (fun _ : Unit => hΞ₀) () hΘ
      (fun θ hθ => by
        obtain ⟨h0, q, _, hq, rfl⟩ := hΘD hθ
        exact ⟨h0, (Spectra.tiltPoint_thetaE_rate hd hv0 q).trans_lt hq⟩)
      (fun θ hθ _ => by
        obtain ⟨h₁, h₂⟩ := Spectra.dirTiltDomain_comparison hd hv0 (hΘD hθ)
        refine ⟨h₁, fun L hL L' hL' κ hκ => h₂ L hL L' hL' κ ?_, fun i hi => (hi rfl).elim⟩
        have h₃ := hκ 1 _ h₁
        rwa [Spectra.prefixSum_one, Spectra.prefixSum_one] at h₃) a₁ hr₁ hδ
    refine ⟨C, c, hC, hc, ?_⟩
    intro φ hk Ω _ P _ X hX θ hθ σ hσ ν dens hν a r hr hrle hξ₀ μ
    refine h φ hk P X hX θ hθ (hΘD hθ).1 σ hσ μ ?_ a r hr hrle
    intro τ hτ
    filter_upwards [Spectra.tilt_measures_directional_energy hd hS hΩ hk hv0
      (hτ ()) Ξ₀ hΞ₀ (fun _ => rfl) rfl ν dens hν] with ω hω
    rw [Measure.sum_fintype, Fintype.sum_unique]
    exact hω.symm

end MatrixChaos
