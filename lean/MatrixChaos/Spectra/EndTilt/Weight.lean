module

public import MatrixChaos.Spectra.RootedBands.RootPath
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Variational.Geometry
import Mathlib.MeasureTheory.Integral.Prod

/-! # The weight of a varying tilt (`12-spectra.tex:173`)

`rootWeight` is the density `w_n(x)` of a tilt `θ_0, θ_1, …` which varies with the band, along the
lengths of the flow in a frame field. Its moments are explicit, and its increments are the
increments of the tilts with fixed parameters times a function of the past. -/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The weight `w_n(x)` of the varying tilt `θ` (`12-spectra.tex:173`). -/
noncomputable abbrev rootWeight (hd : 2 ≤ d) (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (θ : ℕ → Fin d → ℝ) (n : ℕ) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  variableTilt d hd (energyExponent d σS2 β) θ (fun i => bandLengths hE' hΞ i ω x) n

/-- The accumulated cost `Σ_{i<n} (k/2) |θ_i|²` of a varying tilt. -/
@[expose] noncomputable def tiltCost (d : ℕ) (hd : 2 ≤ d) (v : ℝ) (θ : ℕ → Fin d → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, spectraK d hd v / 2 * (θ i ⬝ᵥ θ i)

theorem tiltCost_mono (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) (θ : ℕ → Fin d → ℝ) :
    Monotone (tiltCost d hd v θ) := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ =>
    mul_nonneg (by have := spectraK_pos hd hv; positivity)
      (sum_nonneg fun a _ => mul_self_nonneg (θ i a))

/-- Powers of the weight are weights of the multiple tilt. -/
theorem variableTilt_rpow (hd : 2 ≤ d) (v : ℝ) (θ L : ℕ → Fin d → ℝ) (n : ℕ) (q : ℝ) :
    variableTilt d hd v θ L n ^ q = variableTilt d hd v (fun i => q • θ i) L n *
      Real.exp ((q ^ 2 - q) * tiltCost d hd v θ n) := by
  simp only [variableTilt, tiltCost, ← Real.exp_sum, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem measurable_rootWeight (hk₀1 : k₀ 0 = 1) (hd : 2 ≤ d) (hE' : IsSmoothContVersion hX β E')
    (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (θ : ℕ → Fin d → ℝ) (n : ℕ) : Measurable (Function.uncurry (rootWeight hd hE' hΞ θ n)) :=
  (measurable_variableTilt_bandLengths_prod_past hk₀1 hE' hΞm hΞ hd _ θ n).mono
    (sup_le_sup (MeasurableSpace.comap_mono ((bandPast hX).le n)) le_rfl) le_rfl

/-- `E w_n(x)^q = exp ((q² - q) Σ_{i<n} (k/2)|θ_i|²)`. -/
theorem lintegral_rootWeight_rpow (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ : ℕ → Fin d → ℝ}
    (hθ : ∀ i, θ i ∈ sumZero d) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (q : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (rootWeight hd hE' hΞ θ n ω x ^ q) ∂P =
      ENNReal.ofReal (Real.exp ((q ^ 2 - q) * tiltCost d hd (energyExponent d σS2 β) θ n)) := by
  have hv0 : 0 < energyExponent d σS2 β := by unfold energyExponent tensorB; positivity
  have hθ' (i : ℕ) : q • θ i ∈ sumZero d := by
    change ∑ a, q * θ i a = 0
    rw [← mul_sum, show ∑ a, θ i a = 0 from hθ i, mul_zero]
  simp only [rootWeight, variableTilt_rpow, mul_comm _ (Real.exp _),
    ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_variableTilt (ℱ := bandPast hX) (L := fun j ω => bandLengths hE' hΞ j ω x)
      (measurable_bandLengths (hk₀.apply_zero hd) hE' hΞ x)
      (indep_bandLengths_increment hd hS hΩ hk₀ hβ hv hE' hΞ x)
      (lintegral_exp_bandLengths_increment hd hS hΩ hk₀ hβ hv0 hv hE' hΞ x) hθ', mul_one]

/-- The weight has mean one. -/
theorem lintegral_rootWeight (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ : ℕ → Fin d → ℝ}
    (hθ : ∀ i, θ i ∈ sumZero d) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (rootWeight hd hE' hΞ θ n ω x) ∂P = 1 := by
  simpa using lintegral_rootWeight_rpow hd hS hΩ hk₀ hβ hv hE' hΞ hθ x n 1

/-- Functions of the past at `m` do not see the later factors of the weight. -/
theorem lintegral_rootWeight_mul_past (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ : ℕ → Fin d → ℝ}
    (hθ : ∀ i, θ i ∈ sumZero d) (x : EuclideanSpace ℝ (Fin d)) {m n : ℕ} (hmn : m ≤ n)
    {g : Ω → ℝ≥0∞} (hg : Measurable[bandPast hX m] g) :
    ∫⁻ ω, ENNReal.ofReal (rootWeight hd hE' hΞ θ n ω x) * g ω ∂P =
      ∫⁻ ω, ENNReal.ofReal (rootWeight hd hE' hΞ θ m ω x) * g ω ∂P := by
  have hv0 : 0 < energyExponent d σS2 β := by unfold energyExponent tensorB; positivity
  exact lintegral_variableTilt_mul_past (ℱ := bandPast hX)
    (L := fun j ω => bandLengths hE' hΞ j ω x)
    (measurable_bandLengths (hk₀.apply_zero hd) hE' hΞ x)
    (indep_bandLengths_increment hd hS hΩ hk₀ hβ hv hE' hΞ x)
    (lintegral_exp_bandLengths_increment hd hS hΩ hk₀ hβ hv0 hv hE' hΞ x) hθ hmn hg

/-- The weights are in every `L^q` over a finite spatial measure. -/
theorem memLp_rootWeight (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
    (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ : ℕ → Fin d → ℝ}
    (hθ : ∀ i, θ i ∈ sumZero d) (n : ℕ) {q : ℝ} (hq : 0 < q)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] :
    MemLp (Function.uncurry (rootWeight hd hE' hΞ θ n)) (ENNReal.ofReal q) (P.prod μ) := by
  have hm := measurable_rootWeight (hk₀.apply_zero hd) hd hE' hΞm hΞ θ n
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hq)
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le, lintegral_prod_symm _ (hm.enorm.pow_const q).aemeasurable]
  have he (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
      ‖Function.uncurry (rootWeight hd hE' hΞ θ n) (ω, x)‖ₑ ^ q =
        ENNReal.ofReal (rootWeight hd hE' hΞ θ n ω x ^ q) := by
    have h := (variableTilt_pos hd (energyExponent d σS2 β) θ
      (fun i => bandLengths hE' hΞ i ω x) n).le
    rw [Function.uncurry_apply_pair, Real.enorm_eq_ofReal h, ENNReal.ofReal_rpow_of_nonneg h hq.le]
  simp only [he, lintegral_rootWeight_rpow hd hS hΩ hk₀ hβ hv hE' hΞ hθ, lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- The weight as a function of the fixed tilt with the parameter of the current band. -/
theorem rootWeight_succ_sub (hd : 2 ≤ d) (hE' : IsSmoothContVersion hX β E')
    (hv0 : 0 < energyExponent d σS2 β) (hΞm : Measurable Ξ)
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ : ℕ → Fin d → ℝ}
    (hθ : ∀ i, θ i ∈ sumZero d) (j : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    let W := fun t : ℝ≥0 => tiltWeight σS2 σΩ2 β E' hd hv0 (θ j) (hθ j) Ξ hΞm hΞ t ω x
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
    rootWeight hd hE' hΞ θ (j + 1) ω x - rootWeight hd hE' hΞ θ j ω x =
      rootWeight hd hE' hΞ θ j ω x * (W j)⁻¹ * (W (j + 1 : ℕ) - W j) := by
  intro W
  have hW (n : ℕ) : W n = Real.exp (θ j ⬝ᵥ (bandLengths hE' hΞ n ω x -
      (n : ℝ) • qrDrift d hd (energyExponent d σS2 β)) -
        spectraK d hd (energyExponent d σS2 β) * (θ j ⬝ᵥ θ j) / 2 * n) := by
    simp only [W, tiltWeight, tiltRate_eq hv0, bandLengths, NNReal.coe_natCast]
  have h : W (j + 1 : ℕ) = W j * Real.exp (θ j ⬝ᵥ (bandLengths hE' hΞ (j + 1) ω x -
      bandLengths hE' hΞ j ω x - qrDrift d hd (energyExponent d σS2 β)) -
        spectraK d hd (energyExponent d σS2 β) / 2 * (θ j ⬝ᵥ θ j)) := by
    rw [hW, hW, ← Real.exp_add]
    congr 1
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    push_cast
    ring
  have h0 : W j ≠ 0 := by rw [hW]; exact Real.exp_ne_zero _
  rw [rootWeight, variableTilt_succ, h]
  field_simp

end MatrixChaos.Spectra
