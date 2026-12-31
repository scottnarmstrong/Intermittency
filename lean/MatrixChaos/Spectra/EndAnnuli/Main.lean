module

public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.energyDir
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.openCube
public import MatrixChaos.Frozen.Defs.qrCone
public import MatrixChaos.Frozen.Defs.qrLevel
public import MatrixChaos.Frozen.Defs.qrRate
public import MatrixChaos.Frozen.openCube_isOpen
import MatrixChaos.Common.Dimension.Hausdorff
import MatrixChaos.Common.Direction.BallRatio
import MatrixChaos.Frozen.local_and_global_dimensions
import MatrixChaos.Spectra.BadCells.Domain
import MatrixChaos.Spectra.EndAnnuli.Level
import MatrixChaos.Spectra.EndTilt.Critical
import MatrixChaos.Spectra.EndTilt.Subcritical
import MatrixChaos.Spectra.Moments.Density
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Variational.Geometry
import MatrixChaos.Spectra.Version.SmoothCont

/-! # Lemma 12.10 (`12-spectra.tex:166-168`), the ends of the levels

If the cost `I(z_*)` is less than `d`, the tilted measure of `θ_*` has lower local dimension
`d - I(z_*)` and is carried by the level set. If `I(z_*) = d`, the measures of the tilts which
increase to `θ_*` charge every open set and are carried by the level set, which is therefore not
empty in any cube. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- A measure carried by a level set and charging a bounded open set bounds the dimension of the
level set there from below. -/
private theorem le_hausdorffDim_exactLevelSet {μ σ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsLocallyFiniteMeasure σ] {α s : ℝ} (hs : 0 ≤ s) {V : Set (EuclideanSpace ℝ (Fin d))}
    (hV : IsOpen V) (hb : Bornology.IsBounded V) (h0 : σ V ≠ 0)
    (hdim : ∀ᵐ x ∂σ, (s : EReal) ≤ lowerLocalDim σ x)
    (hlev : ∀ᵐ x ∂σ, lowerLocalDim μ x = α ∧ upperLocalDim μ x = α) :
    (s : EReal) ≤ hausdorffDim (exactLevelSet μ α V hV) := by
  have hVm := hV.measurableSet
  have : IsFiniteMeasure (σ.restrict V) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  have heq := Direction.ae_localDim_withDensity (μ := σ) (f := V.indicator 1)
    (measurable_one.indicator hVm) ENNReal.one_ne_top (fun x => indicator_le_self' (by simp) x)
  rw [withDensity_indicator_one hVm] at heq
  have hne : σ.restrict V ≠ 0 := by rwa [Ne, Measure.restrict_eq_zero]
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hlev)
  refine ((local_and_global_dimensions hne hs).1 ?_ (V \ T) (hVm.diff hTm) ?_).trans
    (hausdorffDim_mono fun x hx => ⟨hx.1, not_not.1 fun h => hx.2 (hT h)⟩)
  · filter_upwards [heq, ae_restrict_of_ae hdim] with x h₁ h₂
    exact h₂.trans h₁.1.ge
  · rw [Measure.restrict_apply (hVm.diff hTm), inter_eq_left.2 sdiff_subset, measure_sdiff_null hT0]
    exact pos_iff_ne_zero.2 h0

private theorem openCube_nonempty (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (openCube a r hr).Nonempty :=
  ⟨WithLp.toLp 2 fun i => a i + r / 2, Metric.mem_ball_self (half_pos hr)⟩

private theorem isBounded_openCube (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    Bornology.IsBounded (openCube a r hr) :=
  ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_closedBall (fun i : Fin d => a i + r / 2) (r / 2))).isBounded.subset
      (preimage_mono Metric.ball_subset_closedBall)

open Spectra in
/-- The bound for a random measure which has the level `α` at almost every root of the tilts
converging to `θ`. -/
private theorem ae_le_hausdorffDim_of_roots [NeZero d] (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    {hX : IsSepNoise P X σS2 σΩ2 k₀} {β : ℝ} (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) (hv0 : 0 < energyExponent d σS2 β)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsSmoothContVersion hX β E') {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ : Fin d → ℝ} (hθ : θ ∈ sumZero d)
    (hI : qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) ≤ d)
    {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hroot : ∀ θ' : ℕ → Fin d → ℝ, (∀ i, θ' i ∈ sumZero d) → (∀ i, θ' i ⬝ᵥ θ' i ≤ θ ⬝ᵥ θ) →
      Tendsto θ' atTop (𝓝 θ) → ∀ (σ : Ω → Measure (EuclideanSpace ℝ (Fin d)))
        (σn : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))), (∀ n, AEMeasurable (σn n) P) →
        (∀ n, ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn n ω)) →
        (∀ n, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
          MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, σn n ω Q ∂P = P A * volume Q) →
        (∀ n, ∀ᵐ ω ∂P, σ ω = (σn n ω).withDensity fun x =>
          ENNReal.ofReal (rootWeight hd hE' (fun _ => hR) θ' n ω x)) →
        ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, lowerLocalDim (μ ω) x = α ∧ upperLocalDim (μ ω) x = α) :
    ∀ᵐ ω ∂P, ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r),
      (((d : ℝ) - qrRate d hd (energyExponent d σS2 β) hv0
        (tiltPoint d hd (energyExponent d σS2 β) θ hθ) : ℝ) : EReal) ≤
        hausdorffDim (exactLevelSet (μ ω) α (openCube a r hr) (openCube_isOpen a r hr)) := by
  rcases hI.lt_or_eq with hlt | heq
  · obtain ⟨σ, σn, _, hσf, -, hσn, hfin, hrect, hσ, -, -, hpos, hdim, -⟩ :=
      exists_subcritical_tilt hd hS hΩ hk₀ hβ hv hv0 hE' hR hθ hlt
    filter_upwards [hroot (fun _ => θ) (fun _ => hθ) (fun _ => le_rfl) tendsto_const_nhds σ σn hσn
      hfin hrect hσ, hpos, hdim] with ω h₁ h₂ h₃ a r hr
    have := hσf ω
    exact le_hausdorffDim_exactLevelSet (sub_nonneg.2 hI) _ (isBounded_openCube a hr)
      (h₂ _ (openCube_isOpen a r hr) (openCube_nonempty a hr)) h₃ h₁
  · have hI' : spectraK d hd (energyExponent d σS2 β) / 2 * (θ ⬝ᵥ θ) ≤ d := by
      rw [tiltRate_eq hv0 hd _ hθ] at hI
      linarith
    obtain ⟨σ, hdata, hpos⟩ := exists_endTilt_measures hd hS hΩ hk₀ hβ hv hE' hR hθ hI'
    choose σn hσn hfin hrect hσ using hdata
    have h (m : ℕ) := hroot (endTilt θ m) (endTilt_mem_sumZero hθ m) (endTilt_dot_self_le θ m)
      (tendsto_endTilt θ m) (σ m) (σn m) (hσn m) (hfin m) (hrect m) (hσ m)
    filter_upwards [ae_all_iff.2 h, hpos] with ω h₁ h₂ a r hr
    obtain ⟨m, hm⟩ := h₂ _ (openCube_isOpen a r hr) (openCube_nonempty a hr)
    rw [heq, sub_self]
    refine hausdorffDim_nonneg ?_
    by_contra hn
    exact hm (measure_mono_null (fun x hxV hx => hn ⟨x, hxV, hx⟩) (ae_iff.1 (h₁ m)))

/-- Lemma 12.10 (`12-spectra.tex:166-168`), ends of the levels: for `z_* ∈ 𝔞` with `I(z_*) ≤ d`, if
either `μ = tr 𝓜_∞` and `z_* ∈ W`, or `μ = ξ · 𝓜_∞ ξ` and `max_i z_{*,i} - z_{*,1} ≤ 1`, then almost
surely `dim_H E_μ(A(z_*); V) ≥ d - I(z_*)` for every open cube `V` (in particular `E_μ(A(z_*); V)`
is not empty). -/
theorem hausdorffDim_exactLevelSet_end (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {zs : Fin d → ℝ} (hzs : zs ∈ sumZero d) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    qrRate d hd v hv0 zs ≤ d →
    (zs ∈ qrCone d → ∀ᵐ ω ∂P, ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r),
      (((d : ℝ) - qrRate d hd v hv0 zs : ℝ) : EReal) ≤
        hausdorffDim (exactLevelSet (ν ω) (qrLevel d v zs) (openCube a r hr) (openCube_isOpen a r hr))) ∧
    ∀ (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1), (∀ i, zs i - zs 0 ≤ 1) →
      ∀ᵐ ω ∂P, ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r),
        (((d : ℝ) - qrRate d hd v hv0 zs : ℝ) : EReal) ≤
          hausdorffDim (exactLevelSet (energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ) (qrLevel d v zs)
            (openCube a r hr) (openCube_isOpen a r hr)) := by
  let : NeZero d := ⟨by omega⟩
  intro v hv0 hI
  obtain ⟨E', hE'⟩ := exists_isSmoothContVersion hd hS.le hΩ
    (fun h => hS.ne' (Prod.ext_iff.1 h).1) hk₀ hX β
  -- the tilt of the end point
  have hk := Spectra.spectraK_pos hd hv0
  have hθ : (spectraK d hd v)⁻¹ • (zs - qrDrift d hd v) ∈ sumZero d := by
    have h₁ : ∑ i, qrDrift d hd v i = 0 := (Spectra.qrDrift_mem_qrCone hd hv0).2
    have h₂ : ∑ i, zs i = 0 := hzs
    change ∑ i, (spectraK d hd v)⁻¹ * (zs i - qrDrift d hd v i) = 0
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, h₁, h₂, sub_zero, mul_zero]
  have hz : tiltPoint d hd v _ hθ = zs := by
    rw [tiltPoint, smul_inv_smul₀ hk.ne', add_sub_cancel]
  have hpos := Spectra.qrLevel_tiltPoint_pos hd hv0 hv hθ (hz.symm ▸ hI)
  have htop {c : ℝ} (h : ∀ i, zs i ≤ c) : topSum 1 (by omega) zs ≤ c :=
    (Spectra.topSum_one_le (by omega) zs).trans (ciSup_le h)
  constructor
  · intro hW
    have h := ae_le_hausdorffDim_of_roots hd hS hΩ hk₀ hβ hv hv0 hE' (one_mem _) hθ
      (hz.symm ▸ hI) fun θ' hθ' hM hlim σ σn hσn hfin hrect hσ =>
        Spectra.ae_rooted_localDims_trace hd hS hΩ hk₀ hβ hv hE' (one_mem _) hθ' hM hlim hθ hσn hfin
          hrect hσ hν hpos (by
            change topSum 1 _ (tiltPoint d hd v _ hθ) ≤ _
            rw [hz]
            exact htop fun i => hW.1 (Fin.zero_le i))
    change ∀ᵐ ω ∂P, ∀ a r hr, (((d : ℝ) - qrRate d hd v hv0 (tiltPoint d hd v _ hθ) : ℝ) :
      EReal) ≤ hausdorffDim (exactLevelSet (ν ω) (qrLevel d v (tiltPoint d hd v _ hθ))
        (openCube a r hr) (openCube_isOpen a r hr)) at h
    rwa [hz] at h
  · intro ξ hξ hgap
    obtain ⟨R, hR, rfl⟩ := Spectra.exists_orthogonal_first_column hξ
    have h := ae_le_hausdorffDim_of_roots hd hS hΩ hk₀ hβ hv hv0 hE' hR hθ
      (hz.symm ▸ hI) fun θ' hθ' hM hlim σ σn hσn hfin hrect hσ =>
        Spectra.ae_rooted_localDims_energyDir hd hS hΩ hk₀ hβ hv hE' hR hθ' hM hlim hθ hσn hfin
          hrect hσ hν hpos hξ (by
            change topSum 1 _ (tiltPoint d hd v _ hθ) -
              tiltPoint d hd v _ hθ 0 ≤ 1
            rw [hz]
            have := htop (c := zs 0 + 1) fun i => by linarith [hgap i]
            linarith)
    change ∀ᵐ ω ∂P, ∀ a r hr, (((d : ℝ) - qrRate d hd v hv0 (tiltPoint d hd v _ hθ) : ℝ) :
      EReal) ≤ hausdorffDim (exactLevelSet (energyDir (ν ω) (dens ω) (hν.1 ω) (fun i => R i 0) hξ)
        (qrLevel d v (tiltPoint d hd v _ hθ)) (openCube a r hr) (openCube_isOpen a r hr)) at h
    rwa [hz] at h

end MatrixChaos
