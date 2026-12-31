module

public import MatrixChaos.Spectra.TiltAssembly.UniformMass
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.openCube_isOpen
public import Mathlib.Analysis.Convex.Basic
import MatrixChaos.Spectra.TiltAssembly.CompactTilts
import MatrixChaos.Spectra.TiltAssembly.NearbyMass
import MatrixChaos.Spectra.TiltAssembly.Domains

/-! Lemma 12.9 for a tilt domain exhausted by compact convex sets (`12-spectra.tex:153–163`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ₀ : Matrix (Fin d) (Fin d) ℝ}

/-- The convergence of the integrals of the indicator of `Q` against the tilts, read as the
convergence of the finite-depth masses of `Q`. -/
theorem tendsto_complexTiltMass_of_indicator (hd : 2 ≤ d) (hv0 : 0 < energyExponent d σS2 β)
    (hE' : IsSmoothContVersion hX β E') (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q) {ω : Ω} {θ : Fin d → ℝ}
    (hθ : θ ∈ sumZero d) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (h : Tendsto (fun j : ℕ => ∫ x, Q.indicator (fun _ => (1 : ℝ)) x *
      tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ (fun _ => Ξ₀) measurable_const (fun _ => hΞ₀) j ω x
        (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ₀) j ω x)) atTop
        (𝓝 (∫ x, Q.indicator (fun _ => (1 : ℝ)) x ∂ν))) :
    Tendsto (fun j : ℕ => (complexTiltMass hd hE' hΞ₀ Q j ω (fun i => (θ i : ℂ))).re) atTop
      (𝓝 (ν Q).toReal) := by
  rw [integral_indicator hQ, setIntegral_const, smul_eq_mul, mul_one] at h
  refine h.congr fun j => ?_
  rw [complexTiltMass_ofReal hd hv0 hE' hΞ₀ Q j ω hθ, Complex.ofReal_re, ← integral_indicator hQ]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ Q
  · simp only [indicator_of_mem hx, one_mul, tiltWeight, frameLog, NNReal.coe_natCast]
  · simp only [indicator_of_notMem hx, zero_mul]

/-- Lemma 12.9 for a union of compact convex sets of tilts with rates bounded below `d`, from the
facts on the tilted measures and the bad masses on each of them. -/
theorem ae_hausdorffDim_exactLevelSet_tilt_iUnion [NeZero d] (hd : 2 ≤ d) (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hv : energyExponent d σS2 β < 2 * d) (hv0 : 0 < energyExponent d σS2 β)
    (hE' : IsSmoothContVersion hX β E') (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {K : ℕ → Set (Fin d → ℝ)}
    (hK : ∀ n, IsCompact (K n)) (hKc : ∀ n, Convex ℝ (K n))
    (hKI : ∀ n, ∀ θ ∈ K n, ∃ hθ : θ ∈ sumZero d, qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) ≤ d - 1 / ((n : ℝ) + 1))
    (hfacts : ∀ n (s : ℝ), 1 < s → s ≤ 2 → (∀ θ ∈ K n, ∃ hθ : θ ∈ sumZero d,
        s * qrRate d hd (energyExponent d σS2 β) hv0
          (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d) →
      ∃ σ : (Fin d → ℝ) → Ω → Measure (EuclideanSpace ℝ (Fin d)),
        (∀ θ ∈ K n, IsTiltLimit hX β hd hv0 θ (fun _ => Ξ₀) (σ θ)) ∧
        (∀ θ ∈ K n, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q →
          Bornology.IsBounded Q → ∀ᵐ ω ∂P, Tendsto (fun j : ℕ =>
            (complexTiltMass hd hE' hΞ₀ Q j ω (fun i => (θ i : ℂ))).re) atTop
              (𝓝 (σ θ ω Q).toReal)) ∧
        (∀ θ ∈ K n, ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
          AEMeasurable (fun ω => σ θ ω A) P ∧ ∫⁻ ω, σ θ ω A ∂P = volume A) ∧
        ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r), r ≤ 1 →
          ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ θ ∈ K n, (∫⁻ ω, (σ θ ω (closedCube a r hr) /
            volume (closedCube a r hr)) ^ (-(2 * d + 3 : ℝ)) ∂P) ≤ M) :
    let v := energyExponent d σS2 β
    let lev (θ : Fin d → ℝ) := qrLevel d v (qrDrift d hd v + spectraK d hd v • θ)
    let rate (θ : Fin d → ℝ) := qrRate d hd v hv0 (qrDrift d hd v + spectraK d hd v • θ)
    (∀ n (σ : (Fin d → ℝ) → Ω → Measure (EuclideanSpace ℝ (Fin d))),
      (∀ θ ∈ K n, IsTiltLimit hX β hd hv0 θ (fun _ => Ξ₀) (σ θ)) →
      ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (δ : ℝ) (hδ : 0 < δ),
        ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ θ ∈ K n, ∀ (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1),
          let H := fun ω => ∑' k : Fin d → ℤ, {k | gridCube a u hu k ⊆ tripleCube a r hr ∧
            IsBadCube (μ ω) (σ θ ω) (lev θ) (rate θ) δ hδ a u hu hu1 k}.indicator
              (fun k => σ θ ω (gridCube a u hu k)) k
          AEMeasurable H P ∧ (∫⁻ ω, H ω ∂P) ≤ ENNReal.ofReal (C * u ^ c)) →
    ∀ᵐ ω ∂P, ∀ θ ∈ ⋃ n, K n, ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r),
      (((d : ℝ) - rate θ : ℝ) : EReal) ≤
        hausdorffDim (exactLevelSet (μ ω) (lev θ) (openCube a r hr) (openCube_isOpen a r hr)) := by
  intro v lev rate hbad
  have h (n i m : ℕ) : ∀ᵐ ω ∂P, ∀ θ ∈ K n, ∀ (V : Set (EuclideanSpace ℝ (Fin d))) (hV : IsOpen V),
      closedCube (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) i) (1 / ((m : ℝ) + 1))
        (by positivity) ⊆ V →
        (((d : ℝ) - rate θ : ℝ) : EReal) ≤ hausdorffDim (exactLevelSet (μ ω) (lev θ) V hV) := by
    have hn : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hm : 1 / ((m : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    obtain ⟨s, hs1, hs2, hs⟩ := exists_momentOrder (c := (d : ℝ) - 1 / ((n : ℝ) + 1)) (D := d)
      (by linarith) (sub_lt_self _ (by positivity))
    have hKD : ∀ θ ∈ K n, ∃ hθ : θ ∈ sumZero d, s * qrRate d hd (energyExponent d σS2 β) hv0
        (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d := fun θ hθ => by
      obtain ⟨h₀, hI⟩ := hKI n θ hθ
      exact ⟨h₀, (mul_le_mul_of_nonneg_left hI (by linarith)).trans_lt hs⟩
    obtain ⟨σ, hσ, hconv, hmean, hinv⟩ := hfacts n s hs1 hs2 hKD
    exact ae_hausdorffDim_exactLevelSet_tilt_compact hd hS hΩ hβ hk₀ hv hv0 hE' hΞ₀ (hK n) (hKc n)
      hs1 hs2 hKD _ (by positivity) hm
      (fun θ hθ => by obtain ⟨_, _, _, _, _, _, _, hl, _⟩ := hσ θ hθ; exact hl)
      hconv hmean (hinv _ _ (by positivity) hm) (hbad n σ hσ _ _ (by positivity))
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun i => ae_all_iff.2 (h n i)]
    with ω hω θ hθ a r hr
  obtain ⟨n, hθn⟩ := mem_iUnion.1 hθ
  obtain ⟨i, m, him⟩ := exists_root_subset_openCube a hr
  exact hω n i m θ hθn _ (openCube_isOpen a r hr) him

end MatrixChaos.Spectra
