module

public import MatrixChaos.Spectra.EndTilt.Weight
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.energyDir
public import MatrixChaos.Frozen.Defs.lowerLocalDim
import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Spectra.Moments.Cube
import MatrixChaos.Spectra.Moments.Restart
import MatrixChaos.Spectra.Tilt.Main
import MatrixChaos.Spectra.Tilt.Directional

/-! # The measure of a fixed tilt below the critical cost

For a tilt `θ` with `I_θ < d` and a constant frame, the data of the tilted measure `σ_θ` of
Lemma 12.5 in the form used at the ends of the levels: vague convergence of the weights, the
restarted measures with their conditional mean and inverse moments, positivity on open sets, and the
lower local dimension. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {R : Matrix (Fin d) (Fin d) ℝ}

private theorem exists_order {I D : ℝ} (h : I < D) : ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ s * I < D := by
  have hc : ContinuousAt (fun s : ℝ => s * I) 1 := (continuous_id.mul continuous_const).continuousAt
  have h1 : ∀ᶠ s in 𝓝[>] (1 : ℝ), s * I < D :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa using h)
  obtain ⟨s, hs, hs2⟩ := (h1.and (Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num))).exists
  exact ⟨s, hs2.1, hs2.2.le, hs⟩

private theorem exists_closedCube_subset {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hne : V.Nonempty) : ∃ k m : ℕ, closedCube
      (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k) (1 / ((m : ℝ) + 1)) (by positivity) ⊆
        V := by
  obtain ⟨x, hx, k, rfl⟩ := (TopologicalSpace.denseRange_denseSeq
    (EuclideanSpace ℝ (Fin d))).inter_open_nonempty V hV hne
  set a := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k
  have hV' : WithLp.toLp 2 ⁻¹' V ∈ 𝓝 (WithLp.ofLp a) :=
    (hV.preimage (PiLp.continuous_toLp 2 _)).mem_nhds hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV'
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine ⟨k, m, fun y hy => hball (a := WithLp.ofLp y) ?_⟩
  have h0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  refine (dist_pi_lt_iff hε).2 fun i => lt_of_le_of_lt ?_ hm
  have h := (dist_le_pi_dist _ _ i).trans (Metric.mem_closedBall.1 hy)
  rw [Real.dist_eq, abs_le] at h ⊢
  change -(1 / ((m : ℝ) + 1) / 2) ≤ y i - (a i + 1 / ((m : ℝ) + 1) / 2) ∧
    y i - (a i + 1 / ((m : ℝ) + 1) / 2) ≤ 1 / ((m : ℝ) + 1) / 2 at h
  constructor <;> linarith [h.1, h.2]

omit [IsProbabilityMeasure P] in
/-- A measure whose cubes have finite inverse moments charges every open set. -/
private theorem ae_open_pos {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (h : ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r), r ≤ 3 →
      AEMeasurable (fun ω => (σ ω (closedCube a r hr) / volume (closedCube a r hr)) ^ (-(3 : ℝ))) P ∧
        ∫⁻ ω, (σ ω (closedCube a r hr) / volume (closedCube a r hr)) ^ (-(3 : ℝ)) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V → V.Nonempty → σ ω V ≠ 0 := by
  have h1 (k m : ℕ) : ∀ᵐ ω ∂P, σ ω (closedCube
      (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k) (1 / ((m : ℝ) + 1))
        (by positivity)) ≠ 0 := by
    have h3 : 1 / ((m : ℝ) + 1) ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    obtain ⟨hm, ht⟩ := h (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) k) _ (by positivity) h3
    filter_upwards [ae_lt_top' hm ht] with ω hω h0
    rw [h0, ENNReal.zero_div, ENNReal.zero_rpow_of_neg (by norm_num)] at hω
    exact lt_irrefl _ hω
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 (h1 k)] with ω hω V hV hne h0
  obtain ⟨k, m, hkm⟩ := exists_closedCube_subset hV hne
  exact hω k m (measure_mono_null hkm h0)

/-- **The measure of a fixed tilt below the critical cost**, in a constant frame. -/
theorem exists_subcritical_tilt [NeZero d] (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) (hv0 : 0 < energyExponent d σS2 β)
    (hE' : IsSmoothContVersion hX β E')
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ : Fin d → ℝ} (hθ : θ ∈ sumZero d)
    (hI : qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d) :
    ∃ (σ : Ω → Measure (EuclideanSpace ℝ (Fin d))) (σn : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d)))
      (C : ℝ), (∀ ω, IsLocallyFiniteMeasure (σ ω)) ∧
      (∀ᵐ ω ∂P, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun T => ∫ x, f x * rootWeight hd hE' (fun _ => hR) (fun _ => θ) T ω x) atTop
          (𝓝 (∫ x, f x ∂σ ω))) ∧
      (∀ n, AEMeasurable (σn n) P) ∧ (∀ n, ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn n ω)) ∧
      (∀ n, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
        MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, σn n ω Q ∂P = P A * volume Q) ∧
      (∀ n, ∀ᵐ ω ∂P, σ ω = (σn n ω).withDensity fun x =>
        ENNReal.ofReal (rootWeight hd hE' (fun _ => hR) (fun _ => θ) n ω x)) ∧
      0 ≤ C ∧
      (∀ (n : ℕ) (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r), 1 ≤ Real.exp n * r →
        Real.exp n * r ≤ 3 → ∀ G, MeasurableSet[bandPast hX n] G →
          ∫⁻ ω in G, (σn n ω (closedCube a r hr) / volume (closedCube a r hr)) ^ (-(3 : ℝ)) ∂P ≤
            ENNReal.ofReal C * P G) ∧
      (∀ᵐ ω ∂P, ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V → V.Nonempty → σ ω V ≠ 0) ∧
      (∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, (((d : ℝ) - qrRate d hd (energyExponent d σS2 β) hv0
        (tiltPoint d hd (energyExponent d σS2 β) θ hθ) : ℝ) : EReal) ≤ lowerLocalDim (σ ω) x) ∧
      (θ = thetaE d → ∀ (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
        (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hν : IsEnergyLimit hX β ν dens) (hξ : (fun i => R i 0) ⬝ᵥ (fun i => R i 0) = 1),
        ∀ᵐ ω ∂P, σ ω = energyDir (ν ω) (dens ω) (hν.1 ω) (fun i => R i 0) hξ) := by
  obtain ⟨s, hs1, hs2, hs⟩ := exists_order hI
  obtain ⟨⟨_, _, hT⟩, hinv⟩ :=
    tilt_measures hd hS hΩ hβ k₀ hv hs1 hs2 (isCompact_singleton (x := θ)) fun θ' h => by
      obtain rfl : θ' = θ := h
      exact ⟨hθ, hs⟩
  obtain ⟨C, hC, hinv⟩ := hinv 3 (by norm_num)
  obtain ⟨_, ⟨σ, hσ⟩, hall⟩ := hT φ hk₀ P X hX θ rfl (fun _ => R) measurable_const (fun _ => hR)
  obtain ⟨_, _, _, _, hrestart, _, _, hdim⟩ := hall σ hσ
  have hw := tiltWeight_ae_eq_variableTilt hd hk₀ hE' hv0 hθ measurable_const (fun _ => hR)
  choose σn ρ hσn _ hρ hdens hlaw hmean using fun n => hrestart E' hE' n
  have hσ' := hσ
  obtain ⟨_, _, _, _, _, _, _, hfin, hlim⟩ := hσ'
  refine ⟨σ, σn, C * 2, hfin, ?_, hσn, fun n => (hdens n).mono fun ω h => h.1, hmean, fun n => ?_,
    by positivity, fun n a r hr h1 h3 G hG => ?_, ae_open_pos fun a r hr h3 => ?_, hdim, ?_⟩
  · filter_upwards [(hlim E' hE').2, hw] with ω h₁ h₂ f hf hfc
    refine (h₁ f hf hfc).congr fun T => integral_congr_ae (.of_forall fun x => ?_)
    exact congrArg (f x * ·) (h₂ T x)
  · filter_upwards [hdens n, hw] with ω h₁ h₂
    refine h₁.2.1.trans (congrArg _ (funext fun x => ?_))
    exact congrArg ENNReal.ofReal (h₂ n x)
  · exact lintegral_restart_rpow_neg_le hC (fun Ξ hm ho τ hτ a r hr hr3 =>
      (hinv φ hk₀ P X hX θ rfl Ξ hm ho τ hτ a r hr hr3).2) n (hρ n) (hlaw n) a hr h1 h3 hG
  · have h := hinv φ hk₀ P X hX θ rfl (fun _ => R) measurable_const (fun _ => hR) σ hσ a r hr h3
    exact ⟨h.1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.2⟩
  · intro he ν dens hν hξ
    exact tilt_measures_directional_energy hd hS hΩ hk₀ hv0 hσ R hR (fun _ => rfl) he ν dens hν

end MatrixChaos.Spectra
