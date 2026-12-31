module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Spectra.Moments.Density
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.energyDir
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Process.Filtration
import MatrixChaos.Spectra.BadCells.Past
import MatrixChaos.Spectra.Moments.Cells
import MatrixChaos.Spectra.Moments.Select
import MatrixChaos.Spectra.Tilt.Directional
import MatrixChaos.Spectra.Tilt.Restart

/-! Inverse moments of a mass which dominates the tilted measures of finitely many deterministic
frame fields, with a frame field selected by the past (`12-spectra.tex:109`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 β : ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}

/-- The conditional law of the restarted measure transfers the inverse moments of the tilted
measures of cubes of side of order one to small cubes. -/
theorem lintegral_restart_rpow_neg_le {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
    {θ : Fin d → ℝ} {p C : ℝ} (hC : 0 < C)
    (hinv : ∀ Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ, Measurable Ξ →
      (∀ x, Ξ x ∈ orthogonalGroup (Fin d) ℝ) →
      ∀ σ : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 θ Ξ σ →
      ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r), r ≤ 3 →
        ∫⁻ ω, (σ ω (closedCube a r hr) / volume (closedCube a r hr)) ^ (-p) ∂P ≤
          ENNReal.ofReal (C * (1 + r ^ (-C))))
    {ℱ : Filtration ℝ≥0 mΩ} (n : ℕ)
    {σn : Ω → Measure (EuclideanSpace ℝ (Fin d))} {ρ : Ω × Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {Ξn : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hρ : ∀ᵐ ω ∂P, IsTiltLimit hX β hd hv0 θ (Ξn ω) fun u => ρ (ω, u))
    (hlaw : ∀ F : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞, Measurable F →
      ∃ g : Ω → ℝ≥0∞, Measurable[ℱ n] g ∧
        (∀ᵐ ω ∂P, g ω = ∫⁻ u, F (Measure.map (fun y => Real.exp (-(n : ℝ)) • y)
          (ENNReal.ofReal (Real.exp (-(d * (n : ℝ)))) • ρ (ω, u))) ∂P) ∧
        ∀ A : Set Ω, MeasurableSet[ℱ n] A → ∫⁻ ω in A, F (σn ω) ∂P = ∫⁻ ω in A, g ω ∂P)
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (h1 : 1 ≤ Real.exp n * r)
    (h3 : Real.exp n * r ≤ 3) {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    ∫⁻ ω in A, (σn ω (closedCube a r hr) / volume (closedCube a r hr)) ^ (-p) ∂P ≤
      ENNReal.ofReal (C * 2) * P A := by
  refine setLIntegral_restart_cube_le (G := fun u => u ^ (-p)) (measurable_id.pow_const _) n a hr
    (fun Ξ hm ho τ hτ => (hinv Ξ hm ho τ hτ _ _ _ h3).trans (ENNReal.ofReal_le_ofReal ?_))
    hρ hlaw hA
  have := Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.2 hC.le)
  gcongr
  linarith

/-- The inverse moment of a mass which dominates the tilted measures of a finite family of frame
fields; the density is that of a frame field selected by the past at time `n`. -/
theorem lintegral_mass_rpow_neg_le [NeZero d] (hk0 : k₀ 0 = 1) (hd : 2 ≤ d)
    (hv0 : 0 < energyExponent d σS2 β)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsSmoothContVersion hX β E') (n : ℕ) {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : MeasurableSet Q) (hQ0 : volume Q ≠ 0) (hQt : volume Q ≠ ⊤) {p r : ℝ} (hp : 0 < p)
    (hpr : p < r) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hR : ∀ (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hΞm : Measurable Ξ)
      (hΞ : ∀ x, Ξ x ∈ orthogonalGroup (Fin d) ℝ),
      ∃ σ σn : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 (thetaE d) Ξ σ ∧
        AEMeasurable σn P ∧
        (∀ᵐ ω ∂P, σ ω = (σn ω).withDensity fun x => ENNReal.ofReal
          (tiltWeight σS2 σΩ2 β E' hd hv0 (thetaE d) thetaE_mem_sumZero Ξ hΞm hΞ n ω x
            (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω x))) ∧
        ∀ A, MeasurableSet[augmentedFiltration P X
            (fun u => measurable_pi_iff.2 (hX.measurable u)) n] A →
          (∀ B, MeasurableSet B → ∫⁻ ω in A, σn ω B ∂P = P A * volume B) ∧
          ∫⁻ ω in A, (σn ω Q / volume Q) ^ (-(p * (1 + r) / (r - p))) ∂P ≤ C * P A)
    {T : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    {Ξ : T → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hΞm : ∀ s, Measurable (Ξ s))
    (hΞ : ∀ s x, Ξ s x ∈ orthogonalGroup (Fin d) ℝ) {S : Ω → T}
    (hS : Measurable[augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u)) n] S)
    {m : Ω → ℝ≥0∞}
    (hm : ∀ s σ, IsTiltLimit hX β hd hv0 (thetaE d) (Ξ s) σ → ∀ᵐ ω ∂P, σ ω Q ≤ m ω) :
    ∫⁻ ω, (m ω / volume Q) ^ (-p) ∂P ≤ C ^ ((r - p) / r) *
      ((volume Q)⁻¹ * ∫⁻ x in Q, ∫⁻ ω, ENNReal.ofReal
        (tiltWeight σS2 σΩ2 β E' hd hv0 (thetaE d) thetaE_mem_sumZero (Ξ (S ω)) (hΞm (S ω))
          (hΞ (S ω)) n ω x (detOneFlow_mul_frame_det_ne_zero hE' (hΞ (S ω)) n ω x)) ^ (-r) ∂P) ^
            (p / r) := by
  choose σ σn hσ hσn hdens hcond using fun s => hR (Ξ s) (hΞm s) (hΞ s)
  refine lintegral_rpow_neg_le_of_selection
    ((augmentedFiltration P X (fun u => measurable_pi_iff.2 (hX.measurable u))).le n)
    hQ hQ0 hQt hS hσn (fun s A hA B hB => (hcond s A hA).1 B hB)
    (W := fun s z => ENNReal.ofReal (tiltWeight σS2 σΩ2 β E' hd hv0 (thetaE d) thetaE_mem_sumZero
      (Ξ s) (hΞm s) (hΞ s) n z.1 z.2 (detOneFlow_mul_frame_det_ne_zero hE' (hΞ s) n z.1 z.2)))
    (fun s => ENNReal.measurable_ofReal.comp
      (measurable_tiltWeight_past hk0 hE' (hΞm s) (hΞ s) n))
    (fun s z => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') (fun s z => ENNReal.ofReal_ne_top)
    hp hpr hC (fun s A hA => (hcond s A hA).2) ?_
  filter_upwards [ae_all_iff.2 hdens, ae_all_iff.2 fun s => hm s (σ s) (hσ s)] with ω h1 h2
  rw [← withDensity_apply _ hQ, ← h1 (S ω)]
  exact h2 (S ω)

/-- The tilted measure at `θ_e` of a frame field with finitely many values is assembled from
directional energies, by locality. -/
theorem tilt_apply_eq_sum_energyDir (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK2 k₀ 1 φ) (hv0 : 0 < energyExponent d σS2 β) [NeZero d]
    (hex : ∀ Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ, Measurable Ξ →
      (∀ x, Ξ x ∈ orthogonalGroup (Fin d) ℝ) → ∃ σ, IsTiltLimit hX β hd hv0 (thetaE d) Ξ σ)
    (hloc : ∀ Ξ Ξ' σ σ', IsTiltLimit hX β hd hv0 (thetaE d) Ξ σ →
      IsTiltLimit hX β hd hv0 (thetaE d) Ξ' σ' → ∀ A, MeasurableSet A → (∀ x ∈ A, Ξ' x = Ξ x) →
        ∀ᵐ ω ∂P, (σ ω).restrict A = (σ' ω).restrict A)
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {c : EuclideanSpace ℝ (Fin d) → ι} (hc : Measurable c)
    {Ξ₀ : ι → Matrix (Fin d) (Fin d) ℝ} (hΞ₀ : ∀ i, Ξ₀ i ∈ orthogonalGroup (Fin d) ℝ)
    (hξ : ∀ i, (fun k => Ξ₀ i k 0) ⬝ᵥ (fun k => Ξ₀ i k 0) = 1)
    {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hσ : IsTiltLimit hX β hd hv0 (thetaE d) (fun x => Ξ₀ (c x)) σ)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q) :
    ∀ᵐ ω ∂P, σ ω Q = ∑ i, energyDir (ν ω) (dens ω) (hν.1 ω) (fun k => Ξ₀ i k 0) (hξ i)
      (Q ∩ c ⁻¹' {i}) := by
  have hcm (i : ι) : MeasurableSet (c ⁻¹' {i}) := hc (measurableSet_singleton i)
  choose τ hτ using fun i => hex (fun _ => Ξ₀ i) measurable_const fun _ => hΞ₀ i
  have h1 (i : ι) := hloc _ _ _ _ hσ (hτ i) (c ⁻¹' {i}) (hcm i) fun x hx => by
    rw [show c x = i from hx]
  have h2 (i : ι) := tilt_measures_directional_energy hd hS hΩ hk hv0 (hτ i) (Ξ₀ i) (hΞ₀ i)
    (fun _ => rfl) rfl ν dens hν
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with ω h1 h2
  have hU : Q = ⋃ i, Q ∩ c ⁻¹' {i} := by
    ext x
    simp
  conv_lhs => rw [hU]
  rw [measure_iUnion (fun i j hij => Set.disjoint_left.2 fun x hx hy =>
    hij (hx.2.symm.trans hy.2)) fun i => hQ.inter (hcm i), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h2 i, ← Measure.restrict_apply hQ, h1 i, Measure.restrict_apply hQ]

end MatrixChaos.Spectra
