module

public import MatrixChaos.Spectra.TiltAssembly.UniformMass
public import MatrixChaos.Spectra.Addresses.Subdivision
public import MatrixChaos.Spectra.TiltAssembly.CellTime
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Convex.Basic
import MatrixChaos.Spectra.TiltAssembly.NearbyMass
import MatrixChaos.Spectra.TiltAssembly.Cells
import MatrixChaos.Spectra.TiltAssembly.Growth
import MatrixChaos.Spectra.TiltUniform.Gradient
import MatrixChaos.Spectra.TiltUniform.ErrorSum
import MatrixChaos.Spectra.TiltUniform.BadTransfer
import MatrixChaos.Spectra.Variational.Geometry
import MatrixChaos.Spectra.Moments.Cube

/-! Versions of the masses of all triadic cells of a root cube at all tilts of a compact convex
set, with their comparison at nearby tilts (Steps 1 and 3 of Lemma 12.9, `12-spectra.tex:157, 161`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

open Addresses

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ₀ : Matrix (Fin d) (Fin d) ℝ}

/-- The number of time steps at scale `t` is at most a constant times the inverse mesh of the
nets. -/
private theorem ceil_cellTime_mul_le {r C₂ δ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hC₂ : 0 ≤ C₂)
    (hδ : 0 ≤ δ) (n : ℕ) (h : δ ≤ 1 / (Real.log 3 * ((n : ℝ) + 1))) :
    (⌈C₂ * cellTime r n⌉₊ : ℝ) * δ ≤ C₂ * (-Real.log r) + C₂ + 1 := by
  have hl := one_le_log_three
  have hT : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr.le hr1)
  have ht : 0 ≤ cellTime r n := (Nat.cast_nonneg n).trans (natCast_le_cellTime hr hr1 n)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm : 1 ≤ Real.log 3 * ((n : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hl (by linarith)
  have hceil := (Nat.ceil_lt_add_one (mul_nonneg hC₂ ht)).le
  have hle := cellTime_le_mesh hr hr1 n
  calc
    _ ≤ (C₂ * cellTime r n + 1) * (1 / (Real.log 3 * ((n : ℝ) + 1))) :=
      mul_le_mul hceil h hδ (by positivity)
    _ = (C₂ * cellTime r n + 1) / (Real.log 3 * ((n : ℝ) + 1)) := mul_one_div _ _
    _ ≤ _ := by
      rw [div_le_iff₀ (zero_lt_one.trans_le hm)]
      nlinarith only [mul_le_mul_of_nonneg_left hle hC₂, hm]

/-- Steps 1 and 3 of Lemma 12.9 for the cells of one root cube. One version of all cell masses is
the limit of the finite-depth masses at every tilt of `K`; it is Lipschitz in the tilt at the root;
and at large depth the masses of tilts at distance `1 / (log 3 (n + 1))` are comparable, up to
errors whose sum over the cells is at most `e^{-(d+2)t}`. -/
theorem exists_uniform_cellMass (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hv : energyExponent d σS2 β < 2 * d) (hv0 : 0 < energyExponent d σS2 β)
    (hE' : IsSmoothContVersion hX β E') (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKc : Convex ℝ K) {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2)
    (hKD : ∀ θ ∈ K, ∃ hθ : θ ∈ sumZero d, s * qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d)
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ mass : Ω → ∀ n : ℕ, TriadicIndex d n → (Fin d → ℝ) → ℝ,
      (∀ θ ∈ K, ∀ n k, AEMeasurable (fun ω => mass ω n k θ) P) ∧
      (∀ᵐ ω ∂P, ∀ n k, ∀ θ ∈ K, Tendsto (fun j =>
        (complexTiltMass hd hE' hΞ₀ (triadicCell a hr n k) j ω (fun i => (θ i : ℂ))).re)
          atTop (𝓝 (mass ω n k θ))) ∧
      (∀ᵐ ω ∂P, ∃ L : ℝ≥0, LipschitzOnWith L (mass ω 0 default) K) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P, ∃ ε : ∀ n : ℕ, TriadicIndex d n → ℝ,
        (∀ n k, 0 ≤ ε n k) ∧ ∀ᶠ n in atTop,
          ∑ k, ε n k ≤ Real.exp (-((d : ℝ) + 2) * cellTime r n) ∧
          ∀ θ ∈ K, ∀ θ' ∈ K, dist θ θ' ≤ 1 / (Real.log 3 * ((n : ℝ) + 1)) →
            ∀ k, mass ω n k θ ≤ C * mass ω n k θ' + (1 + C) * ε n k := by
  classical
  have : NeZero d := ⟨by omega⟩
  let v := energyExponent d σS2 β
  let e : (Fin d → ℝ) → (Fin d → ℂ) := fun θ i => (θ i : ℂ)
  have hK₀ : ∀ θ ∈ K, θ ∈ sumZero d := fun θ hθ => (hKD θ hθ).choose
  obtain ⟨c, A, V, hc, hA, hV, hKV, hlim⟩ := exists_uniform_complexTiltMass (hX := hX) hd hS hΩ hβ
    hk₀ hv hv0 hE' hΞ₀ hK hs1 hs2 hKD
  have hvol (n : ℕ) (k : TriadicIndex d n) : volume (triadicCell a hr n k) ≤ 1 := by
    refine (measure_mono (triadicCell_subset_root a hr n k)).trans ?_
    rw [energyLimit_closedCube_volume, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hr.le hr1)
  choose M E hMm hEm hpath hEint using fun (q : Σ n, TriadicIndex d n) =>
    hlim (triadicCell a hr q.1 q.2) (triadicCell_isClosed a hr q.1 q.2).measurableSet
      (triadicCell_isBounded a hr q.1 q.2) (hvol q.1 q.2)
  obtain ⟨C₁, hC₁, hgrowth⟩ :=
    ae_frameLog_growth (P := P) (hX := hX) hd hS hΩ hβ hk₀ hE' hΞ₀ a hr hr1
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
  have hR' (θ : Fin d → ℝ) (hθ : θ ∈ K) : ‖θ‖ ≤ max R 0 :=
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hθ : ‖θ‖ ≤ R).trans
      (le_max_left _ _)
  let κ := d * (C₁ + ‖qrDrift d hd v‖) + spectraK d hd v * d * max R 0
  have hk := (spectraK_pos hd hv0).le
  have hκ : 0 ≤ κ := by positivity
  let C₂ := (2 * (d : ℝ) + 3) / c
  have hC₂ : 0 < C₂ := by positivity
  let N (n : ℕ) := ⌈C₂ * cellTime r n⌉₊
  let C := Real.exp (κ * (C₂ * (-Real.log r) + C₂ + 1))
  let mass (ω : Ω) (n : ℕ) (k : TriadicIndex d n) (θ : Fin d → ℝ) := (M ⟨n, k⟩ ω (e θ)).re
  refine ⟨mass, fun θ hθ n k => Complex.measurable_re.comp_aemeasurable (hMm ⟨n, k⟩ _ (hKV θ hθ)),
    ?_, ?_, C, (Real.exp_nonneg _), ?_⟩
  · filter_upwards [ae_all_iff.2 hpath] with ω hω
    intro n k θ hθ
    exact (Complex.continuous_re.tendsto _).comp ((hω ⟨n, k⟩).1.tendsto_at (hKV θ hθ))
  · filter_upwards [hpath ⟨0, default⟩] with ω hω
    let T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℂ) :=
      LinearMap.pi fun i => Complex.ofRealCLM.toLinearMap.comp (LinearMap.proj i)
    have hTe : (T : (Fin d → ℝ) → (Fin d → ℂ)) = e := rfl
    have hTc : Continuous e :=
      continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
    obtain ⟨L, hL⟩ := exists_tiltMass_lipschitzOnWith hV (hK.image hTc)
      (by rintro _ ⟨θ, hθ, rfl⟩; exact hKV θ hθ) (hTe ▸ hKc.linear_image T) hω.2.1
    refine ⟨L, LipschitzOnWith.of_dist_le_mul fun θ hθ θ' hθ' => ?_⟩
    refine (hL.dist_le_mul _ (mem_image_of_mem e hθ) _ (mem_image_of_mem e hθ')).trans_eq ?_
    congr 1
    simp only [dist_pi_def, e, nndist_eq_nnnorm, ← Complex.ofReal_sub, Complex.nnnorm_real]
  · have hcard (n : ℕ) : (((Finset.univ : Finset (TriadicIndex d n)).map
        ⟨Sigma.mk n, sigma_mk_injective⟩).card : ℝ) ≤ 1 * Real.exp (d * cellTime r n) := by
      have h3 : ((3 : ℝ) ^ n) ≤ Real.exp (cellTime r n) := by
        rw [← neg_neg (cellTime r n), Real.exp_neg, exp_neg_cellTime hr, inv_div]
        exact le_div_self (by positivity) hr hr1
      rw [Finset.card_map, Finset.card_univ, one_mul, Real.exp_nat_mul]
      simpa using pow_le_pow_left₀ (by positivity) h3 d
    have herr := ae_eventually_tiltErrorSum_le (P := P) d (natCast_le_cellTime hr hr1)
      zero_le_one hc (C₂ := C₂) (by
        dsimp only [C₂]
        rw [mul_div_cancel₀ _ hc.ne']) _ hcard hA (fun _ m q ω => E q m ω)
      (fun j q _ => (hEm q _).aemeasurable) (fun j q _ => hEint q _)
    filter_upwards [herr, hgrowth, ae_all_iff.2 hpath] with ω h₁ h₂ h₃
    have hN : Tendsto N atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_)
        (tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hC₂))
      exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (natCast_le_cellTime hr hr1 n) hC₂.le)
    refine ⟨fun n k => (E ⟨n, k⟩ (N n) ω).toReal, fun _ _ => ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [h₁, hN.eventually h₂] with n hn hL
    rw [Finset.sum_map] at hn
    have hfin (k : TriadicIndex d n) : E ⟨n, k⟩ (N n) ω ≠ ⊤ :=
      ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn)
        (Finset.single_le_sum (f := fun k => E ⟨n, k⟩ (N n) ω) (fun _ _ => zero_le)
          (Finset.mem_univ k))
    refine ⟨?_, ?_⟩
    · rw [← ENNReal.toReal_sum fun k _ => hfin k]
      exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) hn
    · intro θ hθ θ' hθ' hdist k
      have hclose (ϑ : Fin d → ℝ) (hϑ : ϑ ∈ K) : |mass ω n k ϑ -
          (complexTiltMass hd hE' hΞ₀ (triadicCell a hr n k) (N n) ω (e ϑ)).re| ≤
            (E ⟨n, k⟩ (N n) ω).toReal := by
        rw [← Complex.sub_re]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [← toReal_enorm]
        exact ENNReal.toReal_mono (hfin k) ((h₃ ⟨n, k⟩).2.2 (N n) (e ϑ) (hKV ϑ hϑ))
      refine tiltMass_le_of_finiteDepth_comparison (Real.exp_nonneg _) (hclose θ hθ) (hclose θ' hθ')
        ((complexTiltMass_re_le hd hv0 hE' hΞ₀ (triadicCell_isClosed a hr n k).measurableSet
          (triadicCell_isBounded a hr n k)
          (fun x hx => hL x (triadicCell_subset_root a hr n k hx)) (hK₀ θ hθ) (hK₀ θ' hθ')
          (hR' θ hθ) (hR' θ' hθ')).trans ?_)
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) ?_
      · change κ * (N n : ℝ) * ‖θ - θ'‖ ≤ _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (ceil_cellTime_mul_le hr hr1 hC₂.le (norm_nonneg _) n
          (by rwa [← dist_eq_norm])) hκ
      · rw [complexTiltMass_ofReal hd hv0 hE' hΞ₀ _ _ _ (hK₀ θ' hθ'), Complex.ofReal_re]
        exact integral_nonneg fun x => Real.exp_nonneg _

end MatrixChaos.Spectra
