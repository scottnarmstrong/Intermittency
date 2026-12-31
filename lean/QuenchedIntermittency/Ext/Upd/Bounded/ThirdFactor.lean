module

public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import QuenchedIntermittency.Ext.Upd.Bounded.AnnularReduction
import QuenchedIntermittency.Ext.Upd.Bounded.SeparatedHolder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # The exponential moment of the scale coefficients

The third factor of (e.b.holder), `sections/10-bounded.tex:129-155`: the annular series, monotone
convergence, translation to the origin, Hölder over residues and independence. The boundary annuli
contribute the constant `1/(1-q)`, which does not depend on the depth `N`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace QuenchedIntermittency

/-- The exponential of a bounded series is at most the supremum over its partial sums; the series
may diverge. -/
private theorem exp_le_iSup_partial {x a : ℝ} (ha : 0 ≤ a) {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal a + ∑' k, ENNReal.ofReal (c k)) :
    ENNReal.ofReal (Real.exp x) ≤
      ⨆ K : ℕ, ENNReal.ofReal (Real.exp (a + ∑ k ∈ Finset.range K, c k)) := by
  have hs (K : ℕ) : 0 ≤ ∑ k ∈ Finset.range K, c k := Finset.sum_nonneg fun k _ ↦ hc k
  have key (y : ℝ) (hy : y < x) : ENNReal.ofReal (Real.exp y) ≤
      ⨆ K : ℕ, ENNReal.ofReal (Real.exp (a + ∑ k ∈ Finset.range K, c k)) := by
    obtain ⟨K, hK⟩ : ∃ K : ℕ, y ≤ a + ∑ k ∈ Finset.range K, c k := by
      by_contra hcon
      push Not at hcon
      have hy₀ : 0 ≤ y := by
        have := hcon 0
        simp only [Finset.range_zero, Finset.sum_empty] at this
        linarith
      have hle : ENNReal.ofReal x ≤ ENNReal.ofReal y := by
        refine h.trans ?_
        rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
        refine iSup_le fun K ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hc k, ← ENNReal.ofReal_add ha (hs K)]
        exact ENNReal.ofReal_le_ofReal (hcon K).le
      linarith [(ENNReal.ofReal_le_ofReal_iff hy₀).1 hle]
    exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hK)).trans
      (le_iSup (fun K : ℕ ↦ ENNReal.ofReal (Real.exp (a + ∑ k ∈ Finset.range K, c k))) K)
  have ht : Tendsto (fun y ↦ ENNReal.ofReal (Real.exp y)) (𝓝[<] x)
      (𝓝 (ENNReal.ofReal (Real.exp x))) :=
    (ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  exact le_of_tendsto ht (eventually_nhdsWithin_of_forall key)

/-- The weights of the annuli sum to at most the number of scales plus a constant. -/
private theorem sum_annular_weights_le {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (N K : ℕ) :
    ∑ k ∈ Finset.range K, q ^ (k - N) ≤ N + (1 - q)⁻¹ := by
  have hgeom (n : ℕ) : ∑ k ∈ Finset.range n, q ^ k ≤ (1 - q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq.le hq₁]
    exact (summable_geometric_of_lt_one hq.le hq₁).sum_le_tsum _ fun k _ ↦ by positivity
  calc
    _ ≤ ∑ k ∈ Finset.range (N + K), q ^ (k - N) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ Finset.range N, q ^ (k - N) + ∑ k ∈ Finset.range K, q ^ k := by
      rw [Finset.sum_range_add]
      simp
    _ ≤ _ := by
      gcongr
      · refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦
          pow_le_one₀ hq.le hq₁.le).trans_eq ?_
        simp
      · exact hgeom K

section Series

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ}
  {W Wz : ℤ → Ω → ℝ≥0∞} {φ : ℝ≥0∞ → ℝ} {q D : ℝ}

/-- Hölder and independence for a partial sum of the weighted series, at the origin. -/
private theorem lintegral_exp_partial_le (hr : 0 < r) (hW : ∀ i, Measurable (W i))
    (hind : ∀ S : Finset ℤ, (∀ i ∈ S, ∀ j ∈ S, i < j → (r : ℤ) ≤ j - i) →
      iIndepFun (fun i : S ↦ W i) μ)
    (hφ : Measurable φ) (hq : 0 < q) (hq₁ : q < 1) (hD₀ : 0 ≤ D)
    (hD : ∀ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (r * φ (W i ω))) ∂μ ≤ ENNReal.ofReal (Real.exp D))
    (b : ℤ) (N K : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range K, q ^ (k - N) * φ (W (b - k) ω))) ∂μ ≤
      ENNReal.ofReal (Real.exp (D / r * (N + (1 - q)⁻¹))) := by
  have hinj : Set.InjOn (fun k : ℕ ↦ b - (k : ℤ)) (Finset.range K) := fun x _ z _ h ↦ by
    simp only at h; omega
  have hsum (g : ℤ → ℝ) : ∑ i ∈ (Finset.range K).image (fun k : ℕ ↦ b - (k : ℤ)),
      q ^ ((b - i).toNat - N) * g i = ∑ k ∈ Finset.range K, q ^ (k - N) * g (b - k) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (b - (b - (k : ℤ))).toNat = k by omega]
  have h := lintegral_exp_weighted_sum_le (μ := μ) hr (Y := fun i ω ↦ φ (W i ω))
    (fun i ↦ hφ.comp (hW i)) (fun U hU ↦ (hind U hU).comp (fun _ ↦ φ) fun _ ↦ hφ) hD
    (θ := fun i ↦ q ^ ((b - i).toNat - N)) (fun i ↦ ⟨by positivity, pow_le_one₀ hq.le hq₁.le⟩)
    ((Finset.range K).image fun k : ℕ ↦ b - (k : ℤ))
  have hθ := hsum fun _ ↦ 1
  simp only [mul_one] at hθ
  rw [hθ, lintegral_congr fun ω ↦ congrArg (fun x ↦ ENNReal.ofReal (Real.exp x))
    (hsum fun i ↦ φ (W i ω))] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  exact mul_le_mul_of_nonneg_left (sum_annular_weights_le hq hq₁ N K) (by positivity)

/-- Monotone convergence and translation: a variable below `A` plus the weighted series at the cell
centre has the exponential moment given by the interior factors at the origin. -/
private theorem lintegral_exp_series_le (hr : 0 < r) (hW : ∀ i, Measurable (W i))
    (hWz : ∀ i, Measurable (Wz i)) (hlaw : μ.map (fun ω i ↦ Wz i ω) = μ.map (fun ω i ↦ W i ω))
    (hind : ∀ S : Finset ℤ, (∀ i ∈ S, ∀ j ∈ S, i < j → (r : ℤ) ≤ j - i) →
      iIndepFun (fun i : S ↦ W i) μ)
    (hφ : Measurable φ) (hφ₀ : ∀ x, 0 ≤ φ x) (hq : 0 < q) (hq₁ : q < 1) (hD₀ : 0 ≤ D)
    (hD : ∀ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (r * φ (W i ω))) ∂μ ≤ ENNReal.ofReal (Real.exp D))
    (b : ℤ) (N : ℕ) {A : ℝ} (hA : 0 ≤ A) {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂μ, ENNReal.ofReal (X ω) ≤ ENNReal.ofReal A +
      ∑' k : ℕ, ENNReal.ofReal (q ^ (k - N) * φ (Wz (b - k) ω))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (A + D / r * (N + (1 - q)⁻¹))) := by
  let Φ (K : ℕ) (f : ℤ → ℝ≥0∞) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range K, q ^ (k - N) * φ (f (b - k))))
  have hΦ (K : ℕ) : Measurable (Φ K) := by dsimp only [Φ]; fun_prop
  have hterm (k : ℕ) (x : ℝ≥0∞) : 0 ≤ q ^ (k - N) * φ x := mul_nonneg (by positivity) (hφ₀ x)
  have hmono : Monotone Φ := fun K L hKL f ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKL) fun k _ _ ↦ hterm k _))
  have hWzm : Measurable fun ω i ↦ Wz i ω := measurable_pi_iff.2 hWz
  have hWm : Measurable fun ω i ↦ W i ω := measurable_pi_iff.2 hW
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (Real.exp (X ω)) ≤
      ENNReal.ofReal (Real.exp A) * ⨆ K, Φ K fun i ↦ Wz i ω := by
    filter_upwards [hX] with ω hω
    refine (exp_le_iSup_partial hA (fun k ↦ hterm k _) hω).trans_eq ?_
    rw [ENNReal.mul_iSup]
    exact iSup_congr fun K ↦ by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have hsup : ∫⁻ ω, ⨆ K, Φ K (fun i ↦ Wz i ω) ∂μ = ⨆ K, ∫⁻ ω, Φ K (fun i ↦ Wz i ω) ∂μ :=
    lintegral_iSup (fun K ↦ (hΦ K).comp hWzm) fun _ _ h ω ↦ hmono h fun i ↦ Wz i ω
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp A) * ⨆ K, Φ K (fun i ↦ Wz i ω) ∂μ := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (Real.exp A) * ⨆ K, ∫⁻ ω, Φ K (fun i ↦ Wz i ω) ∂μ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsup]
    _ ≤ ENNReal.ofReal (Real.exp A) * ENNReal.ofReal (Real.exp (D / r * (N + (1 - q)⁻¹))) := by
      refine mul_le_mul_right (iSup_le fun K ↦ ?_) _
      rw [← lintegral_map (hΦ K) hWzm, hlaw, lintegral_map (hΦ K) hWm]
      exact lintegral_exp_partial_le hr hW hind hφ hq hq₁ hD₀ hD b N K
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

end Series

/-- **The third factor of (e.b.holder).** `W` is the annular family at the origin and `Wz` the one
at the cell centre, with the same joint law. If the interior factors are at most `e^D` and the
coefficients `ε_j`, `a ≤ j ≤ b`, satisfy (e.b.eps), then, with `N = b + 1 - a` scales,
`E exp(T ∑ ε_j) ≤ exp(T N B + (D/r)(N + 1/(1-q)))`. -/
theorem lintegral_exp_coefficients_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ℕ} (hr : 0 < r) {W Wz : ℤ → Ω → ℝ≥0∞}
    (hW : ∀ i, Measurable (W i)) (hWz : ∀ i, Measurable (Wz i))
    (hlaw : μ.map (fun ω i ↦ Wz i ω) = μ.map (fun ω i ↦ W i ω))
    (hfin : ∀ i, ∀ᵐ ω ∂μ, W i ω ≠ ∞)
    (hind : ∀ S : Finset ℤ, (∀ i ∈ S, ∀ j ∈ S, i < j → (r : ℤ) ≤ j - i) →
      iIndepFun (fun i : S ↦ W i) μ)
    {S C B q T D : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ C) (hB : 0 ≤ B) (hq : 0 < q) (hq₁ : q < 1)
    (hT : 0 ≤ T) (hD₀ : 0 ≤ D)
    (hD : ∀ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (r * (T * (max C (Real.sqrt (S * C)) / (1 - q) *
        min (W i ω).toReal (Real.sqrt (W i ω).toReal))))) ∂μ ≤ ENNReal.ofReal (Real.exp D))
    {a b : ℤ} {N : ℕ} (hN : (N : ℤ) = b + 1 - a) {ε : ℤ → Ω → ℝ} (hε₀ : ∀ j ω, 0 ≤ ε j ω)
    (hε : ∀ j ∈ Finset.Icc a b, ∀ᵐ ω ∂μ, ENNReal.ofReal (ε j ω) ≤ min (ENNReal.ofReal S)
      (ENNReal.ofReal B +
        ENNReal.ofReal C * ∑' i : ℕ, ENNReal.ofReal ((q ^ 2) ^ i) * Wz (j - i) ω)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (T * ∑ j ∈ Finset.Icc a b, ε j ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (T * (N * B) + D / r * (N + (1 - q)⁻¹))) := by
  let G := max C (Real.sqrt (S * C)) / (1 - q)
  have hG : 0 ≤ G := div_nonneg (hC.trans (le_max_left _ _)) (by linarith)
  let φ (x : ℝ≥0∞) : ℝ := T * (G * min x.toReal (Real.sqrt x.toReal))
  have hφ₀ (x : ℝ≥0∞) : 0 ≤ φ x :=
    mul_nonneg hT (mul_nonneg hG (le_min ENNReal.toReal_nonneg (Real.sqrt_nonneg _)))
  have hφ : Measurable φ := by dsimp only [φ]; fun_prop
  have hfin' (i : ℤ) : ∀ᵐ ω ∂μ, Wz i ω ≠ ∞ := by
    have hs : MeasurableSet {f : ℤ → ℝ≥0∞ | f i ≠ ∞} :=
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl
    have h := (ae_map_iff (measurable_pi_iff.2 hW).aemeasurable hs).2 (hfin i)
    rw [← hlaw] at h
    exact (ae_map_iff (measurable_pi_iff.2 hWz).aemeasurable hs).1 h
  refine lintegral_exp_series_le hr hW hWz hlaw hind hφ hφ₀ hq hq₁ hD₀ hD b N
    (mul_nonneg hT (by positivity)) ?_
  filter_upwards [ae_all_iff.2 hfin', (Finset.eventually_all _).2 hε] with ω hω hεω
  have h := sum_coefficients_le_annular_series hS hC hq hq₁ hN (fun j ↦ hε₀ j ω) hω hεω
  rw [ENNReal.ofReal_mul hT, ENNReal.ofReal_mul hT]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [mul_add, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [← ENNReal.ofReal_mul hT]
  exact congrArg ENNReal.ofReal (mul_left_comm _ _ _)

end QuenchedIntermittency
