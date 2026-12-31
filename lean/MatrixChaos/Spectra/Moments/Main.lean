module

public import MatrixChaos.Spectra.Defs
public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.energyDir
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Spectra.Moments.Partition
import MatrixChaos.Spectra.Brownian.Lengths
import MatrixChaos.Spectra.Moments.Ball
import MatrixChaos.Spectra.Moments.Cells
import MatrixChaos.Spectra.Moments.Cube
import MatrixChaos.Spectra.Moments.Density
import MatrixChaos.Spectra.Moments.Limit
import MatrixChaos.Spectra.Moments.Negative
import MatrixChaos.Spectra.Moments.Positive
import MatrixChaos.Spectra.Moments.PositiveOrders
import MatrixChaos.Spectra.Moments.Pressure
import MatrixChaos.Spectra.Moments.Recursion
import MatrixChaos.Spectra.Tilt.Main
import MatrixChaos.Spectra.Version.SmoothCont
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Lemma 12.6, moments of the energy measures (`12-spectra.tex:95-111`). The tilted measures of
Lemma 12.5 are used only at the negative orders. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos

universe uLaw

variable {d : ℕ}

section Negative

variable (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ} (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
  (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hv : energyExponent d σS2 β < 2 * d)

include hS hΩ hβ hv in
/-- The tilted measures at `θ_e`: locality, and for every frame field the restart at time `n`
with inverse moments of the restarted mass of the cubes of side of order `e^{-n}`. -/
private theorem tilt_restart_facts [NeZero d] (hv0 : 0 < energyExponent d σS2 β) {p : ℝ}
    (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀),
      (∀ Ξ Ξ' σ σ', IsTiltLimit hX β hd hv0 (thetaE d) Ξ σ →
        IsTiltLimit hX β hd hv0 (thetaE d) Ξ' σ' → ∀ A, MeasurableSet A → (∀ x ∈ A, Ξ' x = Ξ x) →
          ∀ᵐ ω ∂P, (σ ω).restrict A = (σ' ω).restrict A) ∧
      ∀ E' (hE' : IsSmoothContVersion hX β E') (n : ℕ) (a : EuclideanSpace ℝ (Fin d)) (r : ℝ)
        (hr : 0 < r), 1 ≤ Real.exp n * r → Real.exp n * r ≤ 3 →
      ∀ (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hΞm : Measurable Ξ)
        (hΞ : ∀ x, Ξ x ∈ orthogonalGroup (Fin d) ℝ),
      ∃ σ σn : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsTiltLimit hX β hd hv0 (thetaE d) Ξ σ ∧
        AEMeasurable σn P ∧
        (∀ᵐ ω ∂P, σ ω = (σn ω).withDensity fun x => ENNReal.ofReal
          (tiltWeight σS2 σΩ2 β E' hd hv0 (thetaE d) Spectra.thetaE_mem_sumZero Ξ hΞm hΞ n ω x
            (detOneFlow_mul_frame_det_ne_zero hE' hΞ n ω x))) ∧
        ∀ A, MeasurableSet[augmentedFiltration P X
            (fun u => measurable_pi_iff.2 (hX.measurable u)) n] A →
          (∀ B, MeasurableSet B → ∫⁻ ω in A, σn ω B ∂P = P A * volume B) ∧
          ∫⁻ ω in A, (σn ω (closedCube a r hr) / volume (closedCube a r hr)) ^ (-p) ∂P ≤
            ENNReal.ofReal C * P A := by
  let v := energyExponent d σS2 β
  -- an exponent `s ∈ (1, 2]` with `s I < d`
  let s := 1 + min 1 ((d - v / 2) / v)
  have hgap : 0 < (d - v / 2) / v := div_pos (by change v < 2 * d at hv; linarith) hv0
  have hs1 : 1 < s := lt_add_of_pos_right _ (lt_min one_pos hgap)
  have hs2 : s ≤ 2 := by
    have := min_le_left 1 ((d - v / 2) / v)
    simp only [s]
    linarith
  have hsd : s * (v / 2) < d := by
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 ((d - v / 2) / v)) hv0.le
    rw [div_mul_cancel₀ _ hv0.ne'] at h
    have hv2 : v < 2 * d := hv
    simp only [s]
    linarith
  obtain ⟨⟨_, _, hT⟩, hI⟩ :=
      tilt_measures.{uLaw} hd hS hΩ hβ k₀ hv hs1 hs2 (isCompact_singleton (x := thetaE d)) fun θ hθ => by
    obtain rfl : θ = thetaE d := hθ
    exact ⟨Spectra.thetaE_mem_sumZero, (Spectra.qrRate_thetaE hd hv0).symm ▸ hsd⟩
  obtain ⟨C, hC, hI⟩ := hI p hp
  refine ⟨C * 2, by positivity, fun φ hφ Ω _ P _ X hX => ⟨?_, ?_⟩⟩
  · intro Ξ Ξ' σ σ' hσ hσ' A hA hAe
    have hσ0 := hσ
    have hσ0' := hσ'
    obtain ⟨_, hm, ho, _⟩ := hσ0
    obtain ⟨_, hm', ho', _⟩ := hσ0'
    exact ((hT φ hφ P X hX _ rfl Ξ hm ho).2.2 σ hσ).2.2.2.1 Ξ' hm' ho' A hA hAe σ' hσ'
  · intro E' hE' n a r hr h1 h3 Ξ hΞm hΞ
    obtain ⟨_, ⟨σ, hσ⟩, hall⟩ := hT φ hφ P X hX _ rfl Ξ hΞm hΞ
    obtain ⟨σn, ρ, hσn, _, hρ, hdens, hlaw, hmean⟩ := (hall σ hσ).2.2.2.2.1 E' hE' n
    refine ⟨σ, σn, hσ, hσn, hdens.mono fun ω h => h.2.1, fun A hA =>
      ⟨fun B hB => hmean B hB A hA, ?_⟩⟩
    exact Spectra.lintegral_restart_rpow_neg_le hC (fun Ξ hm ho σ hσ a r hr hr3 =>
      (hI φ hφ P X hX _ rfl Ξ hm ho σ hσ a r hr hr3).2) n hρ hlaw
        a hr h1 h3 hA

/-- An order beyond `p` at which the loss from Hölder's inequality is less than `ε`. -/
private theorem exists_order_near {K₁ K₂ : ℝ → ℝ} (h₁ : Continuous K₁) (h₂ : Continuous K₂) {p ε : ℝ}
    (hp : 0 < p) (hε : 0 < ε) :
    ∃ r, p < r ∧ K₁ (-r) * (p / r) ≤ K₁ (-p) + ε ∧ K₂ (-r) * (p / r) ≤ K₂ (-p) + ε := by
  have h {K : ℝ → ℝ} (hK : Continuous K) :
      ∀ᶠ r in 𝓝[>] p, K (-r) * (p / r) ≤ K (-p) + ε := by
    have hc : ContinuousAt (fun r => K (-r) * (p / r)) p :=
      (hK.comp continuous_neg).continuousAt.mul (continuousAt_const.div continuousAt_id hp.ne')
    have ht := hc.tendsto
    rw [div_self hp.ne', mul_one] at ht
    exact (ht.mono_left nhdsWithin_le_nhds).eventually_le_const (lt_add_of_pos_right _ hε)
  obtain ⟨r, h, hr⟩ := (((h h₁).and (h h₂)).and self_mem_nhdsWithin).exists
  exact ⟨r, hr, h⟩

/-- The moments at a fixed scale in terms of the side of the cube. -/
private theorem scale_bound_le {A D K L p r₁ r : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hr : 0 < r)
    (hr1 : r ≤ 1) {n : ℕ} (hn : |(n : ℝ) + Real.log r| ≤ 1) (hK : K * (p / r₁) ≤ L) :
    A * (D * Real.exp (K * n)) ^ (p / r₁) ≤
      (A * D ^ (p / r₁) * Real.exp |K * (p / r₁)| + 1) * r ^ (-L) := by
  rw [Real.mul_rpow hD (Real.exp_nonneg _), ← Real.exp_mul,
    show K * n * (p / r₁) = K * (p / r₁) * n by ring, ← mul_assoc]
  have h1 := (Spectra.exp_mul_le_rpow (K * (p / r₁)) hr hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr hr1 (neg_le_neg hK)) (Real.exp_nonneg _))
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg hr.le _)

include hS hΩ hβ hv in
/-- Clause (ii) of Lemma 12.6 at the orders `q < 0` (`12-spectra.tex:109`). -/
theorem energyLimit_cube_moments_of_neg :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    ∀ q : ℝ, q < 0 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
        ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (hX : IsSepNoise P X σS2 σΩ2 k₀),
      ∀ (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
        (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hν : IsEnergyLimit hX β ν dens),
        ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r), r ≤ 1 →
      let Q := closedCube a r hr
      let Mt := fun ω => (ν ω Q / volume Q) ^ q
      AEMeasurable Mt P ∧ (∫⁻ ω, Mt ω ∂P) ≤ ENNReal.ofReal (C * r ^ (-traceK d hd v hv0 q - ε)) ∧
      ∀ (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1),
        let Me := fun ω => (energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ Q / volume Q) ^ q
        AEMeasurable Me P ∧ (∫⁻ ω, Me ω ∂P) ≤ ENNReal.ofReal (C * r ^ (-energyK v q - ε)) := by
  let : NeZero d := ⟨by omega⟩
  intro v hv0 q hq ε hε
  obtain ⟨p, hp, rfl⟩ : ∃ p, 0 < p ∧ q = -p := ⟨-q, neg_pos.2 hq, (neg_neg q).symm⟩
  obtain ⟨r₁, hpr, hK₁, hK₂⟩ := exists_order_near (Spectra.continuous_traceK hd hv0)
    (by unfold energyK; fun_prop : Continuous (energyK v)) hp hε
  have hr₁ : 0 < r₁ := hp.trans hpr
  have hrp : 0 < r₁ - p := sub_pos.2 hpr
  have hpr0 : 0 ≤ p / r₁ := by positivity
  obtain ⟨C, hC, h⟩ := tilt_restart_facts hd hS hΩ hβ k₀ hv hv0
    (p := p * (1 + r₁) / (r₁ - p)) (by positivity)
  let A := C ^ ((r₁ - p) / r₁)
  let D := ((d : ℝ) ^ 2) ^ r₁
  let Ct := A * D ^ (p / r₁) * Real.exp |traceK d hd v hv0 (-r₁) * (p / r₁)| + 1
  let Ce := A * 1 ^ (p / r₁) * Real.exp |energyK v (-r₁) * (p / r₁)| + 1
  refine ⟨Ct + Ce, by positivity, fun φ hφ Ω _ P _ X hX ν dens hν a r hr hr1 => ?_⟩
  obtain ⟨E, hE⟩ := exists_isSmoothContVersion hd hS.le hΩ
    (fun h => hS.ne' (congrArg Prod.fst h)) hφ hX β
  intro Q
  have hQ : MeasurableSet Q := Spectra.measurableSet_tiltCube a hr
  have hvol : volume Q = ENNReal.ofReal (r ^ d) := energyLimit_closedCube_volume a hr
  have hQ0 : volume Q ≠ 0 := hvol ▸ (ENNReal.ofReal_pos.2 (pow_pos hr d)).ne'
  have hQt : volume Q ≠ ⊤ := hvol ▸ ENNReal.ofReal_ne_top
  -- the scale `n = ⌊log (1/r)⌋ + 1`
  have hlog : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr.le hr1)
  let n := ⌊-Real.log r⌋₊ + 1
  have hn0 := Nat.floor_le hlog
  have hn1 := Nat.lt_floor_add_one (-Real.log r)
  have hncast : (n : ℝ) = ⌊-Real.log r⌋₊ + 1 := by simp [n]
  have hside : Real.exp n * r = Real.exp (n + Real.log r) := by rw [Real.exp_add, Real.exp_log hr]
  have hn : |(n : ℝ) + Real.log r| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨hloc, hR⟩ := h φ hφ P X hX
  have hR := hR E hE n a r hr (hside ▸ Real.one_le_exp (by linarith))
    (hside ▸ (Real.exp_le_exp.2 (by linarith : (n : ℝ) + Real.log r ≤ 1)).trans
      (by linarith [Real.exp_one_lt_d9]))
  have hL (x) (Ξ : Matrix (Fin d) (Fin d) ℝ) (hΞ : Ξ ∈ orthogonalGroup (Fin d) ℝ) :=
    (qrLog_brownian hd hS hΩ hφ hX hβ hv hE x hΞ).1
  have hpow : ENNReal.ofReal C ^ ((r₁ - p) / r₁) = ENNReal.ofReal A :=
    ENNReal.ofReal_rpow_of_pos hC
  refine ⟨((Spectra.aemeasurable_energyLimit_apply hν hE hQ).div_const _).pow_const _, ?_,
    fun ξ hξ => ⟨((Spectra.aemeasurable_energyDir_apply hν hE hξ hQ
      (Spectra.isBounded_tiltCube a hr)).div_const _).pow_const _, ?_⟩⟩
  · refine (Spectra.lintegral_trace_rpow_neg_le (hE' := hE) hR hL hS hΩ hφ hν hQ hQ0 hQt hp hpr
      ENNReal.ofReal_ne_top hloc).trans ?_
    rw [hpow, ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((scale_bound_le (by positivity) (by positivity) hr hr1 hn
      hK₁).trans ?_)
    rw [neg_add, ← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Real.rpow_nonneg hr.le _)
  · refine (Spectra.lintegral_energyDir_rpow_neg_le (hE' := hE) hR hL hS hΩ hφ hν hQ hQ0 hQt hp hpr
      ENNReal.ofReal_ne_top hξ).trans ?_
    rw [hpow, ← one_mul (Real.exp (energyK _ (-r₁) * n)), ENNReal.ofReal_rpow_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((scale_bound_le (by positivity) zero_le_one hr hr1 hn
      hK₂).trans ?_)
    rw [neg_add, ← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (Real.rpow_nonneg hr.le _)

end Negative

/-- Lemma 12.6 (`12-spectra.tex:95-102`), moments, for `μ = tr 𝓜_∞` (with `K_μ = K_tr`) and
`μ = ξ · 𝓜_∞ ξ` (with `K_μ = K_e`), `τ_μ(q) := d(q - 1) - K_μ(q)`:
(i) `E sup_{B(x, λ e^{-n})} |Γ_n|^p ≤ C_{p,λ} e^{Λ(p) n}` for `p > 0`, `λ ≥ 1`, integers `n ≥ 0`
and `x ∈ ℝ^d`, for a version continuous in `x` (as in `lintegral_iSup_opNorm_sepChaos_le`, Lemma
9.1, which is the case `p ≥ 1`);
(ii) for `q < 2d/v`, `q ≠ 0` and `ε > 0`, `E (μ(Q)/|Q|)^q ≤ C_{q,ε} r^{-K_μ(q) - ε}` for every
cube `Q` of side `r ≤ 1`;
(iii) for a countable family `𝒰` of bounded open cubes covering `ℝ^d`, almost surely
`T̲(q; μ, U) ≥ τ_μ(q)` for all `U ∈ 𝒰` and `q < 2d/v`, `q ≠ 0`; `μ` has no atoms and charges every
nonempty open set. -/
theorem energyLimit_moments (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hv : energyExponent d σS2 β < 2 * d) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    (∀ p : ℝ, 0 < p → ∀ lam : ℝ, 1 ≤ lam → ∃ C : ℝ, 0 < C ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
        ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (hX : IsSepNoise P X σS2 σΩ2 k₀),
      ∀ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
        IsJointVersion hX β E' → (∀ t ω, Continuous (E' t ω)) →
        ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
          let M := fun ω => ⨆ y ∈ Metric.ball x (lam * Real.exp (-(n : ℝ))),
            ENNReal.ofReal (matrixOpNorm (detOneFlow σS2 σΩ2 β E' n ω y) ^ p)
          AEMeasurable M P ∧
            ∫⁻ ω, M ω ∂P ≤ ENNReal.ofReal (C * Real.exp (momentRate d hd v p * n))) ∧
    (∀ q : ℝ, q < 2 * d / v → q ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
        ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (hX : IsSepNoise P X σS2 σΩ2 k₀),
      ∀ (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
        (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hν : IsEnergyLimit hX β ν dens),
        ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), ∀ (hr : 0 < r), r ≤ 1 →
      let Q := closedCube a r hr
      let Mt := fun ω => (ν ω Q / volume Q) ^ q
      AEMeasurable Mt P ∧ (∫⁻ ω, Mt ω ∂P) ≤ ENNReal.ofReal (C * r ^ (-traceK d hd v hv0 q - ε)) ∧
      ∀ (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1),
        let Me := fun ω => (energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ Q / volume Q) ^ q
        AEMeasurable Me P ∧ (∫⁻ ω, Me ω ∂P) ≤ ENNReal.ofReal (C * r ^ (-energyK v q - ε))) ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀)
        (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
        (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hν : IsEnergyLimit hX β ν dens),
        ∀ 𝒰 : Set (EuclideanSpace ℝ (Fin d) × ℝ), 𝒰.Countable →
          ∀ (h𝒰pos : ∀ U ∈ 𝒰, 0 < U.2),
          (⋃ U : 𝒰, openCube U.1.1 U.1.2 (h𝒰pos U.1 U.2)) = univ →
          (∀ᵐ ω ∂P,
            (∀ U (hU : U ∈ 𝒰), ∀ q : ℝ, q < 2 * d / v → ∀ (hq : q ≠ 0),
              ((d * (q - 1) - traceK d hd v hv0 q : ℝ) : EReal) ≤
                lowerPartitionRate (ν ω) q (cubeCells U.1 U.2 (h𝒰pos U hU)) hq
                  1 (by decide) (fun N _ => cubeCells_nonempty U.1 U.2 (h𝒰pos U hU) N)
                    (fun N _ => cubeCells_measurableSet U.1 U.2 (h𝒰pos U hU) N)) ∧
            (∀ x, ν ω {x} = 0) ∧
            ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V → V.Nonempty → 0 < ν ω V) ∧
          ∀ (ξ : Fin d → ℝ) (hξ : ξ ⬝ᵥ ξ = 1),
            ∀ᵐ ω ∂P,
              let μ := energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ
              (∀ U (hU : U ∈ 𝒰), ∀ q : ℝ, q < 2 * d / v → ∀ (hq : q ≠ 0),
                ((d * (q - 1) - energyK v q : ℝ) : EReal) ≤
                  lowerPartitionRate μ q (cubeCells U.1 U.2 (h𝒰pos U hU)) hq
                    1 (by decide) (fun N _ => cubeCells_nonempty U.1 U.2 (h𝒰pos U hU) N)
                      (fun N _ => cubeCells_measurableSet U.1 U.2 (h𝒰pos U hU) N)) ∧
              (∀ x, μ {x} = 0) ∧
              ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V → V.Nonempty → 0 < μ V := by
  let : NeZero d := ⟨by omega⟩
  intro v hv0
  have hd0 : (0 : ℝ) < d := by positivity
  have h2 : ∀ q : ℝ, q < 2 * d / v → q ≠ 0 → ∀ ε : ℝ, 0 < ε → _ := fun q hq hq0 ε hε =>
    hq0.lt_or_gt.elim
      (fun h => energyLimit_cube_moments_of_neg hd hS hΩ hβ k₀ hv
        q h ε hε)
      fun h => energyLimit_cube_moments_of_pos hd hS hΩ hβ k₀ q hq h ε hε
  refine ⟨energyLimit_ball_moments hd hS hΩ k₀, h2, ?_⟩
  intro φ hφ Ω _ P _ X hX ν dens hν 𝒰 h𝒰 h𝒰pos hcover
  -- the open set of orders, a negative rational order and an order above one with `τ > 0`
  let I : Set ℝ := {q | q < 2 * d / v ∧ q ≠ 0}
  have hIo : IsOpen I := (isOpen_lt continuous_id continuous_const).inter isOpen_ne
  have hcrit : 1 < 2 * d / v := (one_lt_div hv0).2 hv
  have hneg (q : ℝ) (hq : q < 0) : q ∈ I := ⟨hq.trans (one_pos.trans hcrit), hq.ne⟩
  let p := (1 + 2 * d / v) / 2
  have hp1 : 1 < p := by simp only [p]; linarith
  have hpc : p < 2 * d / v := by simp only [p]; linarith
  have hp0 : 0 < p := one_pos.trans hp1
  have hKe : energyK v p < d * (p - 1) := by
    have h : v / 2 * p < d := by
      have := (lt_div_iff₀ hv0).1 hpc
      linarith
    exact mul_lt_mul_of_pos_right h (sub_pos.2 hp1)
  have hu : ((-1 : ℚ) : ℝ) < 0 := by norm_num
  have main {K : ℝ → ℝ} (hK : Continuous K) (hKp : K p < d * (p - 1)) (μ hμ) :=
    energyLimit_ae_cube_consequences_of_normalized_moments (P := P) (by omega) μ 𝒰 h𝒰 h𝒰pos hcover
      hIo (fun h => h.2 rfl) hK.continuousOn hp0 ⟨hpc, hp0.ne'⟩ hKp hu (hneg _ hu) hμ
  refine ⟨?_, fun ξ hξ => ?_⟩
  · refine (main (Spectra.continuous_traceK hd hv0)
      (by rwa [Spectra.traceK_eq_energyK hd hv0 hp0.le]) ν fun q hq ε hε => ?_).mono
        fun ω h => ⟨fun U hU q hq hq0 => h.1 U hU q ⟨hq, hq0⟩ hq0, h.2⟩
    obtain ⟨C, hC, h⟩ := h2 q hq.1 hq.2 ε hε
    exact ⟨C, hC.le, fun a r hr hr1 =>
      ⟨(h φ hφ P X hX ν dens hν a r hr hr1).1, (h φ hφ P X hX ν dens hν a r hr hr1).2.1⟩⟩
  · refine (main (by unfold energyK; fun_prop : Continuous (energyK v)) hKe
      (fun ω => energyDir (ν ω) (dens ω) (hν.1 ω) ξ hξ) fun q hq ε hε => ?_).mono
        fun ω h => ⟨fun U hU q hq hq0 => h.1 U hU q ⟨hq, hq0⟩ hq0, h.2⟩
    obtain ⟨C, hC, h⟩ := h2 q hq.1 hq.2 ε hε
    exact ⟨C, hC.le, fun a r hr hr1 => (h φ hφ P X hX ν dens hν a r hr hr1).2.2 ξ hξ⟩

end MatrixChaos
