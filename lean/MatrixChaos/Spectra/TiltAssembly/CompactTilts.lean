module

public import MatrixChaos.Spectra.TiltAssembly.UniformMass
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import Mathlib.Analysis.Convex.Basic
import MatrixChaos.Frozen.openCube_isOpen
import MatrixChaos.Spectra.TiltAssembly.CellMass
import MatrixChaos.Spectra.TiltAssembly.Cells
import MatrixChaos.Spectra.TiltAssembly.LimitMass
import MatrixChaos.Spectra.TiltAssembly.NetBadMass
import MatrixChaos.Spectra.TiltAssembly.Transfer
import MatrixChaos.Spectra.TiltUniform.Positivity
import MatrixChaos.Spectra.Moments.Cube

/-! The common event of Lemma 12.9 for one compact convex set of tilts and one root cube
(`12-spectra.tex:157–163`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

open Addresses

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ₀ : Matrix (Fin d) (Fin d) ℝ}

omit [IsProbabilityMeasure P] in
/-- A finite inverse moment of the normalized mass of a cube bounds that of its mass. -/
private theorem lintegral_rpow_neg_le {m : Ω → ℝ≥0∞} {V M : ℝ≥0∞} (hV0 : V ≠ 0) (hVt : V ≠ ⊤)
    (p : ℝ) (h : (∫⁻ ω, (m ω / V) ^ (-p) ∂P) ≤ M) : (∫⁻ ω, m ω ^ (-p) ∂P) ≤ V ^ (-p) * M := by
  have he (ω : Ω) : m ω ^ (-p) = V ^ (-p) * (m ω / V) ^ (-p) := by
    conv_lhs => rw [← ENNReal.mul_div_cancel hV0 hVt (b := m ω)]
    rw [ENNReal.mul_rpow_eq_ite]
    simp [hV0, hVt]
  simp only [he]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hV0 hVt)]
  exact mul_le_mul' le_rfl h

omit [IsProbabilityMeasure P] in
/-- Null sets of the mean measure are null for almost every sample. -/
private theorem ae_eq_zero_of_mean {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hmean : ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      AEMeasurable (fun ω => ν ω A) P ∧ ∫⁻ ω, ν ω A ∂P = volume A)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (h0 : volume A = 0) :
    ∀ᵐ ω ∂P, ν ω A = 0 :=
  (lintegral_eq_zero_iff' (hmean A hA).1).1 ((hmean A hA).2.trans h0)

/-- Lemma 12.9 for the tilts of a compact convex set and the cubes containing one closed root. The
inputs are the five facts on the tilted measures `σ θ` and the bad mass that the proof uses: the
measures are locally finite, the finite-depth masses of bounded Borel sets converge, the mean is
Lebesgue, one inverse moment of the root mass is finite uniformly in the tilt, and the expected bad
mass is a power of the side. -/
theorem ae_hausdorffDim_exactLevelSet_tilt_compact [NeZero d] (hd : 2 ≤ d) (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hv : energyExponent d σS2 β < 2 * d) (hv0 : 0 < energyExponent d σS2 β)
    (hE' : IsSmoothContVersion hX β E') (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKc : Convex ℝ K) {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2)
    (hKD : ∀ θ ∈ K, ∃ hθ : θ ∈ sumZero d, s * qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d)
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {σ : (Fin d → ℝ) → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hσ : ∀ θ ∈ K, ∀ ω, IsLocallyFiniteMeasure (σ θ ω))
    (hconv : ∀ θ ∈ K, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q →
      Bornology.IsBounded Q → ∀ᵐ ω ∂P, Tendsto (fun j : ℕ =>
        (complexTiltMass hd hE' hΞ₀ Q j ω (fun i => (θ i : ℂ))).re) atTop (𝓝 (σ θ ω Q).toReal))
    (hmean : ∀ θ ∈ K, ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      AEMeasurable (fun ω => σ θ ω A) P ∧ ∫⁻ ω, σ θ ω A ∂P = volume A)
    (hinv : ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ θ ∈ K,
      (∫⁻ ω, (σ θ ω (closedCube a r hr) / volume (closedCube a r hr)) ^
        (-(2 * d + 3 : ℝ)) ∂P) ≤ M) :
    let v := energyExponent d σS2 β
    let lev (θ : Fin d → ℝ) := qrLevel d v (qrDrift d hd v + spectraK d hd v • θ)
    let rate (θ : Fin d → ℝ) := qrRate d hd v hv0 (qrDrift d hd v + spectraK d hd v • θ)
    (∀ (δ : ℝ) (hδ : 0 < δ), ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ θ ∈ K,
      ∀ (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1),
        let H := fun ω => ∑' k : Fin d → ℤ, {k | gridCube a u hu k ⊆ tripleCube a r hr ∧
          IsBadCube (μ ω) (σ θ ω) (lev θ) (rate θ) δ hδ a u hu hu1 k}.indicator
            (fun k => σ θ ω (gridCube a u hu k)) k
        AEMeasurable H P ∧ (∫⁻ ω, H ω ∂P) ≤ ENNReal.ofReal (C * u ^ c)) →
    ∀ᵐ ω ∂P, ∀ θ ∈ K, ∀ (V : Set (EuclideanSpace ℝ (Fin d))) (hV : IsOpen V),
      closedCube a r hr ⊆ V →
        (((d : ℝ) - rate θ : ℝ) : EReal) ≤ hausdorffDim (exactLevelSet (μ ω) (lev θ) V hV) := by
  intro v lev rate hbad
  have hK₀ : K ⊆ sumZero d := fun θ hθ => (hKD θ hθ).choose
  obtain ⟨mass, hmm, hmlim, hmLip, C, hC, hcomp⟩ := exists_uniform_cellMass (hX := hX) hd hS hΩ hβ
    hk₀ hv hv0 hE' hΞ₀ hK hKc hs1 hs2 hKD a hr hr1
  obtain ⟨T, hTK, hTnet, hTbad⟩ := exists_nets_ae_tsum_badMass_ne_top (P := P) (μ := μ) (σ := σ)
    (lev := lev) (rate := rate) hK.isBounded a hr hr1 hbad
  -- the fixed-tilt identity
  have hfix (θ : Fin d → ℝ) (hθ : θ ∈ K) : ∀ᵐ ω ∂P, ∀ n k,
      ENNReal.ofReal (mass ω n k θ) = σ θ ω (triadicCell a hr n k) := by
    have h : ∀ᵐ ω ∂P, ∀ n k, Tendsto (fun j : ℕ => (complexTiltMass hd hE' hΞ₀
        (triadicCell a hr n k) j ω (fun i => (θ i : ℂ))).re) atTop
          (𝓝 (σ θ ω (triadicCell a hr n k)).toReal) := by
      rw [ae_all_iff]
      intro n
      rw [ae_all_iff]
      exact fun k => hconv θ hθ _ (triadicCell_isClosed a hr n k).measurableSet
        (triadicCell_isBounded a hr n k)
    filter_upwards [h, hmlim] with ω h₁ h₂ n k
    have := hσ θ hθ ω
    rw [tendsto_nhds_unique (h₂ n k θ hθ) (h₁ n k), ENNReal.ofReal_toReal]
    exact ((triadicCell_isBounded a hr n k).measure_lt_top).ne
  -- positivity at the root
  have hpos : ∀ᵐ ω ∂P, ∀ θ ∈ K, 0 < mass ω 0 default θ := by
    obtain ⟨M, hM, hinv⟩ := hinv
    have hV : volume (closedCube a r hr) = ENNReal.ofReal (r ^ d) :=
      energyLimit_closedCube_volume a hr
    have hV0 : volume (closedCube a r hr) ≠ 0 := by
      rw [hV]
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hVt : volume (closedCube a r hr) ≠ ⊤ := by
      rw [hV]
      exact ENNReal.ofReal_ne_top
    refine ae_tiltMass_pos_of_inverse_moments hK.isBounded (fun θ hθ => hmm θ hθ 0 default) hmLip
      (p := 2 * d + 3) (by linarith) (M := volume (closedCube a r hr) ^ (-(2 * d + 3 : ℝ)) * M)
      (ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_ne_zero hV0 hVt).lt_top hM) fun θ hθ => ?_
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_rpow_neg_le hV0 hVt _ (hinv θ hθ))
    filter_upwards [hfix θ hθ] with ω hω
    rw [hω 0 default, triadicCell_zero]
  -- the countably many net tilts
  have hnet : ∀ᵐ ω ∂P, ∀ n, ∀ θ ∈ T n,
      (∀ k, ENNReal.ofReal (mass ω n k θ) = σ θ ω (triadicCell a hr n k)) ∧
      (∀ i j : TriadicIndex d n, i ≠ j →
        σ θ ω (triadicCell a hr n i ∩ triadicCell a hr n j) = 0) ∧
      ∀ k : TriadicIndex d n,
        let Q := tripleCube (a + WithLp.toLp 2 (fun i => (r / 3 ^ n) * (k i : ℝ))) (r / 3 ^ n)
          (by positivity)
        σ θ ω (closure Q \ Q) = 0 := by
    rw [ae_all_iff]
    intro n
    refine (ae_ball_iff (T n).countable_toSet).2 fun θ hθT => ?_
    have hθ := hTK n hθT
    have h₂ : ∀ᵐ ω ∂P, ∀ i j : TriadicIndex d n, i ≠ j →
        σ θ ω (triadicCell a hr n i ∩ triadicCell a hr n j) = 0 := by
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      intro j
      by_cases hij : i = j
      · exact .of_forall fun _ h => absurd hij h
      · filter_upwards [ae_eq_zero_of_mean (hmean θ hθ) ((triadicCell_isClosed a hr n i).inter
          (triadicCell_isClosed a hr n j)).measurableSet (volume_triadicCell_inter a hr hij)]
          with ω hω _ using hω
    have h₃ := ae_all_iff.2 fun k : TriadicIndex d n => ae_eq_zero_of_mean (hmean θ hθ)
      (isClosed_closure.measurableSet.diff (show IsOpen (tripleCube
        (a + WithLp.toLp 2 (fun i => (r / 3 ^ n) * (k i : ℝ))) (r / 3 ^ n) (by positivity)) from
          openCube_isOpen _ _ _).measurableSet) (volume_closure_tripleCube_diff _ _)
    filter_upwards [hfix θ hθ, h₂, h₃] with ω h₁ h₂ h₃ using ⟨h₁ n, h₂, h₃⟩
  filter_upwards [hmlim, hcomp, hTbad, hpos, hnet] with ω hlim hcomp hTbad hpos hnet
  obtain ⟨ε, hε, hcomp⟩ := hcomp
  have hrate : ∀ θ ∈ K, rate θ < d := by
    intro θ hθ
    obtain ⟨_, h⟩ := hKD θ hθ
    change s * rate θ < d at h
    rcases lt_or_ge (rate θ) 0 with h0 | h0
    · exact h0.trans_le (Nat.cast_nonneg d)
    · exact (le_mul_of_one_le_left h0 hs1.le).trans_lt h
  refine fun θ hθ => hausdorffDim_exactLevelSet_of_net_badMass hd hv0 hK.isBounded hK₀ hr hr1
    (mass := mass ω) (σ := fun θ => σ θ ω)
    (fun n k θ hθ => ge_of_tendsto' (hlim n k θ hθ) fun j =>
      complexTiltMass_re_nonneg hd hv0 hE' hΞ₀ _ j ω (hK₀ hθ))
    (fun n k θ hθ => sum_children_eq_of_tendsto_complexTiltMass hd hE' hΞ₀ a hr
      (fun n k => hlim n k θ hθ) n k)
    hpos hC hε hcomp hTK hTnet (fun n θ hθ => (hnet n θ hθ).1) (fun n θ hθ => (hnet n θ hθ).2.1)
    (fun n θ hθ => (hnet n θ hθ).2.2) hTbad θ hθ (hrate θ hθ)

end MatrixChaos.Spectra
