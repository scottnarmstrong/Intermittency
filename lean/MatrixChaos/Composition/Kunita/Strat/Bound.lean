module

public import MatrixChaos.Composition.Driver.Basic
public import MatrixChaos.Composition.Kunita.Sum.Grid
public import MatrixChaos.Composition.Kunita.Strat.Majorant
import MatrixChaos.Composition.Kunita.Sum.Drift
import MatrixChaos.Composition.Kunita.Sum.Isometry

/-! # The Stratonovich sums differ from the Itô sums by `O(√δ + r)` in `L¹`

For a flow driver `V`, a coefficient `c` bounded by `B`, an adapted point process `X` which follows the
Euler scheme up to errors `ρ_j` (`X_{j+1} - X_j = -c_j (V_{j+1} - V_j)(X_j) + ρ_j`) with
`E ‖ρ_j‖² ≤ r² s²`, `E ‖X_{j+1} - X_j‖⁴ ≤ K s⁴` and `E ‖X_j‖⁸ ≤ M` along the grid of `N` steps of size
`s² = (b - a) / N`, the sums `fieldStochSum θ` and `fieldStochSum 0` differ by at most `C (s + r)` in `L¹`,
where `C` depends on the driver only through `C₀` and polynomially on `θ`, `B`, `K`, `M`, `b - a`
(`sections/07-pf-composition.tex:3`, Kun86 Thm 2.4.3). The difference is `-θ ∑ c_j² f_j'(X_j) f_j(X_j)` (a
martingale transform, of order `s` in `L²` by the isometry and the drift cancellation `drift_zero`) plus the
terms of `Majorant.lean` (order `s³ + r s²` per step). For a merely continuous coefficient `c` only `r → 0`
holds, not `r = O(s)`.
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

universe u

variable {d : ℕ} {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private theorem strat_grid_sub {a b : ℝ≥0} {N : ℕ} (k : ℕ) :
    ((kunitaGrid a b N (k + 1) - kunitaGrid a b N k : ℝ≥0) : ℝ) = ((b - a : ℝ≥0) : ℝ) / N := by
  have e : kunitaGrid a b N (k + 1) = kunitaGrid a b N k + (b - a) / N := by
    unfold kunitaGrid
    push_cast
    rw [add_mul, one_mul, add_div, add_assoc]
  rw [e, add_tsub_cancel_left]
  simp

variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {c : ℝ≥0 → ℝ} {a b : ℝ≥0} {N : ℕ}

/-- The difference of the sums is a sum over the steps. -/
private theorem strat_sub_eq (θ : ℝ) (ω : Ω) :
    fieldStochSum θ c W X a b N ω - fieldStochSum 0 c W X a b N ω =
      ∑ j ∈ range N, (θ * c (kunitaGrid a b N j)) •
        ((W (kunitaGrid a b N (j + 1)) ω (X (kunitaGrid a b N (j + 1)) ω) -
          W (kunitaGrid a b N j) ω (X (kunitaGrid a b N (j + 1)) ω)) -
        (W (kunitaGrid a b N (j + 1)) ω (X (kunitaGrid a b N j) ω) -
          W (kunitaGrid a b N j) ω (X (kunitaGrid a b N j) ω))) := by
  rw [fieldStochSum_zero, fieldStochSum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [kunitaGrid, Nat.cast_add, Nat.cast_one]
  module

/-- **The Stratonovich and the Itô sums of Kunita differ by `O(s)` in `L¹`.** -/
theorem IsFlowDriver.exists_lintegral_stratonovich_le (h : IsFlowDriver P 𝓕 s₀ Λ V) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ≥0}, s₀ ≤ a → a ≤ b → b ≤ Λ → ∀ {N : ℕ} {s : ℝ}, 0 < N → 0 < s →
      s ^ 2 = ((b - a : ℝ≥0) : ℝ) / N → ∀ {θ B K M r : ℝ} {c : ℝ≥0 → ℝ},
      (∀ u ∈ Set.Icc a b, |c u| ≤ B) → 0 ≤ K → 0 ≤ M → 0 ≤ r →
      ∀ {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}, (∀ t ∈ Set.Icc a b, Measurable[𝓕 t] (X t)) →
      (∀ j < N, ∫⁻ ω, ‖X (kunitaGrid a b N (j + 1)) ω - X (kunitaGrid a b N j) ω +
        c (kunitaGrid a b N j) • (V (kunitaGrid a b N (j + 1)) ω (X (kunitaGrid a b N j) ω) -
          V (kunitaGrid a b N j) ω (X (kunitaGrid a b N j) ω))‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (r ^ 2 * s ^ 2)) →
      (∀ j < N, ∫⁻ ω, ‖X (kunitaGrid a b N (j + 1)) ω - X (kunitaGrid a b N j) ω‖ₑ ^ 4 ∂P ≤
        ENNReal.ofReal (K * s ^ 4)) →
      (∀ j ≤ N, ∫⁻ ω, ‖X (kunitaGrid a b N j) ω‖ₑ ^ 8 ∂P ≤ ENNReal.ofReal M) →
      ∫⁻ ω, ‖fieldStochSum θ c V X a b N ω - fieldStochSum 0 c V X a b N ω‖ₑ ∂P ≤
        ENNReal.ofReal (C * (1 + θ ^ 2 * B ^ 4 * ((b - a : ℝ≥0) : ℝ) +
          |θ| * B * ((b - a : ℝ≥0) : ℝ) * (1 + K + M)) * (s + r)) := by
  obtain ⟨A, hA, hdrift⟩ := h.exists_drift_bound
  obtain ⟨C₁, hC₁, hstep⟩ := h.exists_step_majorant hd
  refine ⟨1 + A + C₁, by positivity, fun {a b} hs hab hb {N s} hN hs0 hss {θ B K M r c} hcB hK hM hr
    {X} hX hρ hZ hY => ?_⟩
  set τ : ℕ → ℝ≥0 := kunitaGrid a b N with hτdef
  set L : ℝ := ((b - a : ℝ≥0) : ℝ) with hL
  have hτ : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ := fun k hk =>
    ⟨hs.trans (le_kunitaGrid k), kunitaGrid_mono k.le_succ,
      (kunitaGrid_le hab (Nat.succ_le_of_lt hk)).trans hb⟩
  have hτI : ∀ k ≤ N, τ k ∈ Set.Icc a b := fun k hk => ⟨le_kunitaGrid k, kunitaGrid_le hab hk⟩
  have hNs : (N : ℝ) * s ^ 2 = L := by
    rw [hss]; field_simp
  have hB : 0 ≤ B := (abs_nonneg _).trans (hcB a ⟨le_rfl, hab⟩)
  set f : ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun j ω z => V (τ (j + 1)) ω z - V (τ j) ω z with hf
  set m : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun j ω =>
    fderiv ℝ (f j ω) (X (τ j) ω) (f j ω (X (τ j) ω)) with hm
  set T : Ω → EuclideanSpace ℝ (Fin d) := fun ω =>
    ∑ j ∈ range N, (θ * c (τ j) ^ 2) • m j ω with hT
  -- the martingale part
  have hmart : MemLp T 2 P ∧ ∫ ω, ‖T ω‖ ^ 2 ∂P ≤ N * (θ ^ 2 * B ^ 4 * (A * s ^ 4)) := by
    have hd' : ∀ k < N, Measurable[𝓕 (τ (k + 1))] (m k) ∧ MemLp (m k) 2 P ∧
        ∫ ω, ‖m k ω‖ ^ 2 ∂P ≤ A * s ^ 4 ∧ P[m k | 𝓕 (τ k)] =ᵐ[P] 0 := fun k hk => by
      obtain ⟨h1, h2, h3, h4⟩ := hdrift (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2
        (Y := X (τ k)) (hX _ (hτI k hk.le))
      refine ⟨h1, h2, ?_, h4⟩
      rwa [strat_grid_sub, ← hss, ← pow_mul] at h3
    obtain ⟨hmem, hbd⟩ := kunita_weighted_sum_le h hτ (H := fun k _ => θ * c (τ k) ^ 2)
      (w := fun _ => |θ| * B ^ 2) (ξ := m) (fun k _ => measurable_const)
      (fun k hk ω => by
        have := hcB _ (hτI k hk.le)
        rw [abs_mul, abs_of_nonneg (sq_nonneg (c (τ k)))]
        exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (c (τ k)), sq_abs (c (τ k))])
          (abs_nonneg _))
      (fun k hk => (hd' k hk).1) (fun k hk => (hd' k hk).2.1) (fun k hk => (hd' k hk).2.2.2)
    refine ⟨hmem, hbd.trans ?_⟩
    calc ∑ k ∈ range N, (|θ| * B ^ 2) ^ 2 * ∫ ω, ‖m k ω‖ ^ 2 ∂P
        ≤ ∑ _k ∈ range N, (|θ| * B ^ 2) ^ 2 * (A * s ^ 4) :=
          sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hd' k (mem_range.1 hk)).2.2.1
            (sq_nonneg _)
      _ = _ := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_pow, sq_abs, ← pow_mul]
  -- the step terms
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Ω → ℝ≥0∞, ∀ j < N, Measurable (g j) ∧
      (∀ ω, ‖(θ * c (τ j)) • (f j ω (X (τ (j + 1)) ω) - f j ω (X (τ j) ω)) +
        (θ * c (τ j) ^ 2) • m j ω‖ₑ ≤ g j ω) ∧
      ∫⁻ ω, g j ω ∂P ≤ ENNReal.ofReal (C₁ * (|θ| * B * (1 + K + M)) * (s ^ 3 + r * s ^ 2)) := by
    have hex : ∀ j, j < N → ∃ g : Ω → ℝ≥0∞, Measurable g ∧
        (∀ ω, ‖(θ * c (τ j)) • (f j ω (X (τ (j + 1)) ω) - f j ω (X (τ j) ω)) +
          (θ * c (τ j) ^ 2) • m j ω‖ₑ ≤ g ω) ∧
        ∫⁻ ω, g ω ∂P ≤ ENNReal.ofReal (C₁ * (|θ| * B * (1 + K + M)) * (s ^ 3 + r * s ^ 2)) := fun j hj =>
      hstep (hτ j hj).1 (hτ j hj).2.1 (hτ j hj).2.2 hs0 (by rw [strat_grid_sub]; exact hss)
        (hcB _ (hτI j hj.le)) hK hM hr (hX _ (hτI j hj.le)) (hX _ (hτI (j + 1) hj))
        (hρ j hj) (hZ j hj) (hY j hj.le) (hY (j + 1) hj)
    choose! g hg using hex
    exact ⟨g, hg⟩
  -- assembly
  have hpt : ∀ ω, ‖fieldStochSum θ c V X a b N ω - fieldStochSum 0 c V X a b N ω‖ₑ ≤
      ∑ j ∈ range N, g j ω + ‖T ω‖ₑ := fun ω => by
    have e : fieldStochSum θ c V X a b N ω - fieldStochSum 0 c V X a b N ω =
        ∑ j ∈ range N, ((θ * c (τ j)) • (f j ω (X (τ (j + 1)) ω) - f j ω (X (τ j) ω)) +
          (θ * c (τ j) ^ 2) • m j ω) - T ω := by
      rw [strat_sub_eq, hT, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => (add_sub_cancel_right _ _).symm
    rw [e]
    refine enorm_sub_le.trans (add_le_add ((enorm_sum_le _ _).trans ?_) le_rfl)
    exact sum_le_sum fun j hj => (hg j (mem_range.1 hj)).2.1 ω
  have hT1 : ∫⁻ ω, ‖T ω‖ₑ ∂P ≤ ENNReal.ofReal ((1 + A * (θ ^ 2 * B ^ 4 * L)) * s) := by
    have hsq : ∫⁻ ω, ‖T ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (N * (θ ^ 2 * B ^ 4 * (A * s ^ 4))) := by
      have hi := hmart.1.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
      have e : ∀ ω, ENNReal.ofReal (‖T ω‖ ^ 2) = ‖T ω‖ₑ ^ 2 := fun ω => by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      simp only [← e]
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => by positivity)]
      exact ENNReal.ofReal_le_ofReal hmart.2
    have := strat_lintegral_mul_le (P := P) (f := fun _ => (1 : ℝ≥0∞)) (g := fun ω => ‖T ω‖ₑ)
      measurable_const (σ := s) (α := 1) (β := N * (θ ^ 2 * B ^ 4 * (A * s ^ 4))) hs0
      zero_le_one (by positivity) (by simp) hsq
    simp only [one_mul] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    have : (N : ℝ) * (θ ^ 2 * B ^ 4 * (A * s ^ 4)) = (N * s ^ 2) * (θ ^ 2 * B ^ 4 * A) * s ^ 2 := by
      ring
    rw [this, hNs]
    field_simp
  have hsum : ∑ j ∈ range N, ∫⁻ ω, g j ω ∂P ≤
      ENNReal.ofReal (C₁ * (|θ| * B * (1 + K + M)) * (L * (s + r))) := by
    calc ∑ j ∈ range N, ∫⁻ ω, g j ω ∂P
        ≤ ∑ _j ∈ range N, ENNReal.ofReal (C₁ * (|θ| * B * (1 + K + M)) * (s ^ 3 + r * s ^ 2)) :=
          sum_le_sum fun j hj => (hg j (mem_range.1 hj)).2.2
      _ = _ := by
          rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← hNs]
          ring
  calc _ ≤ ∫⁻ ω, (∑ j ∈ range N, g j ω + ‖T ω‖ₑ) ∂P := lintegral_mono hpt
    _ = ∑ j ∈ range N, ∫⁻ ω, g j ω ∂P + ∫⁻ ω, ‖T ω‖ₑ ∂P := by
        rw [lintegral_add_left (Finset.measurable_sum _ fun j hj => (hg j (mem_range.1 hj)).1),
          lintegral_finsetSum _ fun j hj => (hg j (mem_range.1 hj)).1]
    _ ≤ ENNReal.ofReal (C₁ * (|θ| * B * (1 + K + M)) * (L * (s + r))) +
        ENNReal.ofReal ((1 + A * (θ ^ 2 * B ^ 4 * L)) * s) := add_le_add hsum hT1
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ θ ^ 2 * B ^ 4 * L := by positivity
        have h2 : 0 ≤ |θ| * B * L * (1 + K + M) := by positivity
        have h3 := mul_nonneg hs0.le (mul_nonneg hA h1)
        nlinarith [mul_nonneg hs0.le (mul_nonneg hC₁ h2), mul_nonneg hs0.le (mul_nonneg hA h2),
          mul_nonneg hs0.le h1, mul_nonneg hs0.le h2, mul_nonneg hs0.le hC₁, mul_nonneg hs0.le hA,
          mul_nonneg hs0.le (mul_nonneg hC₁ h1)]

end MatrixChaos
