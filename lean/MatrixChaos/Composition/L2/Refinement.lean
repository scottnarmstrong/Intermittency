module

public import MatrixChaos.Composition.Driver.Basic
public import MatrixChaos.Composition.Driver.Euler
import MatrixChaos.Composition.L2.Freeze
import MatrixChaos.Composition.L2.Recursion
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # The refinement recursion for Euler compositions

The positions `Y` of an Euler composition along a monotone sequence of times `τ`: moments of the
increments, the error of replacing the fine steps of a block by one coarse step, and the `L^q`
distance between the positions of a sequence and of a subsequence `τ ∘ σ` of its times
(`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 → ℝ≥0 → ℝ} {τ : ℕ → ℝ≥0} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- Positions along monotone times are adapted. -/
private theorem flowDriver_measurable_position (h : IsFlowDriver P 𝓕 s₀ Λ V) (hτ : Monotone τ)
    (h0 : s₀ ≤ τ 0) (hΛ : ∀ n, τ n ≤ Λ) (hY0 : Measurable[𝓕 (τ 0)] (Y 0))
    (hY : ∀ n ω, Y (n + 1) ω = flowStep V b (τ n) (τ (n + 1)) ω (Y n ω)) (n : ℕ) :
    Measurable[𝓕 (τ n)] (Y n) := by
  induction n with
  | zero => exact hY0
  | succ n ih =>
    have hn : s₀ ≤ τ n := h0.trans (hτ (Nat.zero_le _))
    have hstep : τ n ≤ τ (n + 1) := hτ n.le_succ
    have ih' : Measurable[𝓕 (τ (n + 1))] (Y n) := ih.mono (h.mono _ _ hn hstep) le_rfl
    rw [show Y (n + 1) = fun ω => Y n ω + b (τ n) (τ (n + 1)) •
      (V (τ (n + 1)) ω (Y n ω) - V (τ n) ω (Y n ω)) from funext (hY n)]
    exact ih'.add
      ((h.measurable_increment_comp hn hstep (hΛ _) ih').const_smul (b (τ n) (τ (n + 1))))

/-- Moment of the displacement between two indices: it is of the order of the elapsed time. -/
theorem flowDriver_exists_position_sub_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a a', a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℕ → ℝ≥0) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)), Monotone τ →
      s₀ ≤ τ 0 → (∀ n, τ n ≤ Λ) → Measurable[𝓕 (τ 0)] (Y 0) →
      (∀ n ω, Y (n + 1) ω = flowStep V b (τ n) (τ (n + 1)) ω (Y n ω)) →
      ∀ m n, m ≤ n → MemLp (fun ω => Y n ω - Y m ω) q P ∧
        ∫ ω, ‖Y n ω - Y m ω‖ ^ q ∂P ≤ C * ((τ n : ℝ) - τ m) ^ ((q : ℝ) / 2) := by
  have hq0 : q ≠ 0 := by omega
  have h1q : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  obtain ⟨A, hA0, hA⟩ := h.exists_increment_moments q
  obtain ⟨C, hC0, hC⟩ := flowDriver_martingaleSum_le (q := (q : ℝ)) (by exact_mod_cast hq)
  refine ⟨C * (B ^ q * A), mul_nonneg hC0 (mul_nonneg (pow_nonneg hB0 _) hA0), ?_⟩
  intro τ Y hτ h0 hΛ hY0 hY m n hmn
  have hmeas := flowDriver_measurable_position h hτ h0 hΛ hY0 hY
  have hs : ∀ i, s₀ ≤ τ i := fun i => h0.trans (hτ (Nat.zero_le _))
  have hst : ∀ i, τ i ≤ τ (i + 1) := fun i => hτ i.le_succ
  let ℱ : Filtration ℕ mΩ :=
    ⟨fun k => 𝓕 (τ (m + k)), fun i j hij => h.mono _ _ (hs _) (hτ (by omega)), fun _ => h.le _⟩
  let S (i : ℕ) (ω : Ω) := b (τ i) (τ (i + 1)) •
    (V (τ (i + 1)) ω (Y i ω) - V (τ i) ω (Y i ω))
  have hinc := fun i => h.increment_at_adapted hq0 (hs i) (hst i) (hΛ _)
    (fun y => (hA _ _ (hs i) (hst i) (hΛ _) y y).1) (hmeas i)
  have hS : ∀ i, MemLp (S i) q P := fun i => (hinc i).1.const_smul (b (τ i) (τ (i + 1)))
  have hScond : ∀ i, P[S i | 𝓕 (τ i)] =ᵐ[P] 0 := fun i => by
    filter_upwards [condExp_smul (μ := P) (b (τ i) (τ (i + 1)))
        (fun ω => V (τ (i + 1)) ω (Y i ω) - V (τ i) ω (Y i ω)) (𝓕 (τ i)),
      h.condExp_increment_at_adapted (hs i) (hst i) (hΛ _) (hmeas i)
        ((hinc i).1.integrable h1q)] with ω e₁ e₂
    refine e₁.trans ?_
    rw [Pi.smul_apply, e₂, Pi.zero_apply, smul_zero]
  have hSq : ∀ i, ∫ ω, ‖S i ω‖ ^ q ∂P ≤ B ^ q * A * ((τ (i + 1) : ℝ) - τ i) ^ ((q : ℝ) / 2) := by
    intro i
    simp only [S, norm_smul, mul_pow, Real.norm_eq_abs]
    rw [integral_const_mul, mul_assoc, ← NNReal.coe_sub (hst i)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hB _ _ (hst i) (hΛ _)) _) (hinc i).2
      (integral_nonneg fun ω => pow_nonneg (norm_nonneg _) _) (pow_nonneg hB0 _)
  have key := hC P (F := EuclideanSpace ℝ (Fin d)) ℱ
    (fun k => (τ (m + k + 1) : ℝ) - τ (m + k)) (B ^ q * A) (n - m) (fun k => S (m + k))
    (fun k _ => sub_nonneg.2 (NNReal.coe_le_coe.2 (hst _)))
    (mul_nonneg (pow_nonneg hB0 _) hA0)
    (fun k _ => by
      have hYk : Measurable[𝓕 (τ (m + k + 1))] (Y (m + k)) :=
        (hmeas _).mono (h.mono _ _ (hs _) (hst _)) le_rfl
      exact ((h.measurable_increment_comp (hs _) (hst _) (hΛ _) hYk).const_smul
        (b (τ (m + k)) (τ (m + k + 1)))).stronglyMeasurable)
    (fun k _ => by simpa only [ENNReal.ofReal_natCast] using hS (m + k))
    (fun k _ => hScond (m + k))
    (fun k _ => by simpa only [Real.rpow_natCast] using hSq (m + k))
  have hnm : m + (n - m) = n := Nat.add_sub_cancel' hmn
  have hsum := sum_range_sub (fun k => (τ (m + k) : ℝ)) (n - m)
  have hsumS : ∀ ω, ∑ k ∈ range (n - m), S (m + k) ω = Y n ω - Y m ω := fun ω => by
    have h₁ := sum_range_sub (fun k => Y (m + k) ω) (n - m)
    simp only [← add_assoc, add_zero, hnm] at h₁
    rw [← h₁]
    refine sum_congr rfl fun k _ => ?_
    rw [hY]
    simp only [flowStep, S, add_sub_cancel_left]
  simp only [← add_assoc, add_zero, hnm] at hsum
  rw [hsum] at key
  simpa only [hsumS, ENNReal.ofReal_natCast, Real.rpow_natCast] using key

/-- **One coarse step against the fine steps of a block.** The error `R` of replacing the fine steps
`m, …, n - 1` by the single step with multiplier `b (τ m) (τ n)` is conditionally centred given
`𝓕 (τ m)`, and is small in `L^q` when the block is short and the multipliers differ from
`b (τ m) (τ n)` by at most `η`: `E ‖R‖^q ≤ C (Δ^{q/2} + η^q) Δ^{q/2}` with `Δ = τ n - τ m`. -/
theorem flowDriver_exists_block_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a a', a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℕ → ℝ≥0) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)), Monotone τ →
      s₀ ≤ τ 0 → (∀ n, τ n ≤ Λ) → Measurable[𝓕 (τ 0)] (Y 0) →
      (∀ n ω, Y (n + 1) ω = flowStep V b (τ n) (τ (n + 1)) ω (Y n ω)) →
      ∀ m n, m ≤ n → ∀ η : ℝ, 0 ≤ η →
      (∀ i, m ≤ i → i < n → |b (τ i) (τ (i + 1)) - b (τ m) (τ n)| ≤ η) →
      let R := fun ω => Y n ω - Y m ω -
        b (τ m) (τ n) • (V (τ n) ω (Y m ω) - V (τ m) ω (Y m ω))
      MemLp R q P ∧ P[R | 𝓕 (τ m)] =ᵐ[P] 0 ∧
        ∫ ω, ‖R ω‖ ^ q ∂P ≤
          C * (((τ n : ℝ) - τ m) ^ ((q : ℝ) / 2) + η ^ q) * ((τ n : ℝ) - τ m) ^ ((q : ℝ) / 2) := by
  have hq0 : q ≠ 0 := by omega
  have h1q : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  obtain ⟨A, hA0, hA⟩ := h.exists_increment_moments q
  obtain ⟨C₁, hC₁0, hC₁⟩ := flowDriver_exists_position_sub_le h hB0 hB hq
  obtain ⟨C, hC0, hC⟩ := flowDriver_martingaleSum_le (q := (q : ℝ)) (by exact_mod_cast hq)
  have hBq : 0 ≤ B ^ q := pow_nonneg hB0 _
  refine ⟨C * (2 ^ (q - 1) * A * (B ^ q * C₁ + 1)), by positivity, ?_⟩
  intro τ Y hτ h0 hΛ hY0 hY m n hmn η hη hbη R
  have hmeas := flowDriver_measurable_position h hτ h0 hΛ hY0 hY
  have hs : ∀ i, s₀ ≤ τ i := fun i => h0.trans (hτ (Nat.zero_le _))
  have hst : ∀ i, τ i ≤ τ (i + 1) := fun i => hτ i.le_succ
  set Δ : ℝ := (τ n : ℝ) - τ m with hΔ
  have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (NNReal.coe_le_coe.2 (hτ hmn))
  let ℱ : Filtration ℕ mΩ :=
    ⟨fun k => 𝓕 (τ (m + k)), fun i j hij => h.mono _ _ (hs _) (hτ (by omega)), fun _ => h.le _⟩
  have hmeas_m : ∀ i, m ≤ i → Measurable[𝓕 (τ i)] (Y m) := fun i hi =>
    (hmeas m).mono (h.mono _ _ (hs _) (hτ hi)) le_rfl
  let G (i : ℕ) (Z : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :=
    V (τ (i + 1)) ω (Z ω) - V (τ i) ω (Z ω)
  let ξ (i : ℕ) (ω : Ω) := b (τ i) (τ (i + 1)) • G i (Y i) ω - b (τ m) (τ n) • G i (Y m) ω
  have hG : ∀ i (Z : Ω → EuclideanSpace ℝ (Fin d)), Measurable[𝓕 (τ i)] Z →
      MemLp (G i Z) q P ∧
        ∫ ω, ‖G i Z ω‖ ^ q ∂P ≤ A * ((τ (i + 1) - τ i : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) :=
    fun i Z hZ => h.increment_at_adapted hq0 (hs i) (hst i) (hΛ _)
      (fun y => (hA _ _ (hs i) (hst i) (hΛ _) y y).1) hZ
  have hGc : ∀ i (Z : Ω → EuclideanSpace ℝ (Fin d)), Measurable[𝓕 (τ i)] Z →
      P[G i Z | 𝓕 (τ i)] =ᵐ[P] 0 := fun i Z hZ =>
    h.condExp_increment_at_adapted (hs i) (hst i) (hΛ _) hZ ((hG i Z hZ).1.integrable h1q)
  have hξ : ∀ i, m ≤ i → MemLp (ξ i) q P := fun i hi =>
    ((hG i _ (hmeas i)).1.const_smul (b (τ i) (τ (i + 1)))).sub
      ((hG i _ (hmeas_m i hi)).1.const_smul (b (τ m) (τ n)))
  have hξc : ∀ i, m ≤ i → P[ξ i | 𝓕 (τ i)] =ᵐ[P] 0 := fun i hi => by
    have h₁ := ((hG i _ (hmeas i)).1.const_smul (b (τ i) (τ (i + 1)))).integrable h1q
    have h₂ := ((hG i _ (hmeas_m i hi)).1.const_smul (b (τ m) (τ n))).integrable h1q
    filter_upwards [condExp_sub h₁ h₂ (𝓕 (τ i)),
      condExp_smul (μ := P) (b (τ i) (τ (i + 1))) (G i (Y i)) (𝓕 (τ i)),
      condExp_smul (μ := P) (b (τ m) (τ n)) (G i (Y m)) (𝓕 (τ i)),
      hGc i _ (hmeas i), hGc i _ (hmeas_m i hi)] with ω e₁ e₂ e₃ e₄ e₅
    refine e₁.trans ?_
    rw [Pi.sub_apply]
    refine (congrArg₂ (· - ·) e₂ e₃).trans ?_
    simp only [Pi.smul_apply, e₄, e₅, Pi.zero_apply, smul_zero, sub_zero]
  have hξq : ∀ i, m ≤ i → i < n → ∫ ω, ‖ξ i ω‖ ^ q ∂P ≤
      2 ^ (q - 1) * (B ^ q * (A * C₁ * Δ ^ ((q : ℝ) / 2)) + η ^ q * A) *
        ((τ (i + 1) : ℝ) - τ i) ^ ((q : ℝ) / 2) := fun i hmi hin => by
    set w : ℝ := ((τ (i + 1) : ℝ) - τ i) ^ ((q : ℝ) / 2) with hw
    have hw' : ((τ (i + 1) - τ i : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) = w := by
      rw [NNReal.coe_sub (hst i)]
    have hw0 : 0 ≤ w :=
      Real.rpow_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (hst i))) _
    have hpos := hC₁ τ Y hτ h0 hΛ hY0 hY m i hmi
    have hposq : ∫ ω, ‖Y i ω - Y m ω‖ ^ q ∂P ≤ C₁ * Δ ^ ((q : ℝ) / 2) := by
      refine hpos.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (sub_nonneg.2 (NNReal.coe_le_coe.2 (hτ hmi))) ?_ (by positivity)) hC₁0)
      exact sub_le_sub_right (NNReal.coe_le_coe.2 (hτ hin.le)) _
    have htwo := h.increment_sub_at_adapted hq0 (hs i) (hst i) (hΛ _)
      (fun x y => (hA _ _ (hs i) (hst i) (hΛ _) x y).2) (hmeas i) (hmeas_m i hmi)
      (hpos.1.integrable_norm_pow hq0)
    have htwoq : ∫ ω, ‖G i (Y i) ω - G i (Y m) ω‖ ^ q ∂P ≤
        A * w * (C₁ * Δ ^ ((q : ℝ) / 2)) := by
      refine htwo.2.2.trans ?_
      rw [hw']
      exact mul_le_mul_of_nonneg_left hposq (mul_nonneg hA0 hw0)
    have hGq : ∫ ω, ‖G i (Y m) ω‖ ^ q ∂P ≤ A * w := hw' ▸ (hG i _ (hmeas_m i hmi)).2
    have hint₁ : Integrable (fun ω => ‖G i (Y i) ω - G i (Y m) ω‖ ^ q) P :=
      htwo.1.integrable_norm_pow hq0
    have hint₂ : Integrable (fun ω => ‖G i (Y m) ω‖ ^ q) P :=
      (hG i _ (hmeas_m i hmi)).1.integrable_norm_pow hq0
    have hpt : ∀ ω, ‖ξ i ω‖ ^ q ≤ 2 ^ (q - 1) *
        (B ^ q * ‖G i (Y i) ω - G i (Y m) ω‖ ^ q + η ^ q * ‖G i (Y m) ω‖ ^ q) := fun ω => by
      have hsplit : ξ i ω = b (τ i) (τ (i + 1)) • (G i (Y i) ω - G i (Y m) ω) +
          (b (τ i) (τ (i + 1)) - b (τ m) (τ n)) • G i (Y m) ω := by
        simp only [ξ, smul_sub, sub_smul]
        abel
      have hn : ‖ξ i ω‖ ≤ B * ‖G i (Y i) ω - G i (Y m) ω‖ + η * ‖G i (Y m) ω‖ := by
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hB _ _ (hst i) (hΛ _)) (norm_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hbη i hmi hin) (norm_nonneg _)
      refine (pow_le_pow_left₀ (norm_nonneg _) hn q).trans ?_
      simpa only [mul_pow] using add_pow_le (mul_nonneg hB0 (norm_nonneg _))
        (mul_nonneg hη (norm_nonneg _)) q
    refine (integral_mono ((hξ i hmi).integrable_norm_pow hq0)
      (((hint₁.const_mul _).add (hint₂.const_mul _)).const_mul _) hpt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hint₁.const_mul _) (hint₂.const_mul _),
      integral_const_mul, integral_const_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linear_combination mul_le_mul_of_nonneg_left htwoq hBq +
      mul_le_mul_of_nonneg_left hGq (pow_nonneg hη q)
  have hnm : m + (n - m) = n := Nat.add_sub_cancel' hmn
  have hsumR : ∀ ω, ∑ k ∈ range (n - m), ξ (m + k) ω = R ω := fun ω => by
    have h₁ := sum_range_sub (fun k => Y (m + k) ω) (n - m)
    have h₂ := sum_range_sub (fun k => V (τ (m + k)) ω (Y m ω)) (n - m)
    simp only [← add_assoc, add_zero, hnm] at h₁ h₂
    have h₃ : ∀ k, b (τ (m + k)) (τ (m + k + 1)) • G (m + k) (Y (m + k)) ω =
        Y (m + k + 1) ω - Y (m + k) ω := fun k => by
      rw [hY]
      simp only [flowStep, G, add_sub_cancel_left]
    simp only [ξ, R]
    rw [sum_sub_distrib, ← smul_sum]
    simp only [h₃]
    simp only [G, h₁, h₂]
  have hRsum : R = ∑ k ∈ range (n - m), ξ (m + k) :=
    funext fun ω => by rw [Finset.sum_apply, hsumR]
  have hRmem : MemLp R q P :=
    hRsum ▸ memLp_finsetSum' _ fun k _ => hξ _ (Nat.le_add_right _ _)
  refine ⟨hRmem, ?_, ?_⟩
  · have hzero : ∀ k ∈ range (n - m), P[ξ (m + k) | 𝓕 (τ m)] =ᵐ[P] 0 := fun k _ => by
      have hle : 𝓕 (τ m) ≤ 𝓕 (τ (m + k)) := h.mono _ _ (hs _) (hτ (Nat.le_add_right _ _))
      refine (condExp_condExp_of_le hle (h.le _)).symm.trans ?_
      refine (condExp_congr_ae (hξc _ (Nat.le_add_right _ _))).trans ?_
      rw [condExp_zero]
    rw [hRsum]
    refine (condExp_finsetSum (fun k _ => (hξ _ (Nat.le_add_right m k)).integrable h1q) _).trans ?_
    filter_upwards [(range (n - m)).eventually_all.2 hzero] with ω hω
    rw [Finset.sum_apply]
    exact sum_eq_zero hω
  · set M : ℝ := 2 ^ (q - 1) * (B ^ q * (A * C₁ * Δ ^ ((q : ℝ) / 2)) + η ^ q * A) with hM
    have hΔq : 0 ≤ Δ ^ ((q : ℝ) / 2) := Real.rpow_nonneg hΔ0 _
    have hηq : 0 ≤ η ^ q := pow_nonneg hη _
    have hM0 : 0 ≤ M := by positivity
    have key := hC P (F := EuclideanSpace ℝ (Fin d)) ℱ
      (fun k => (τ (m + k + 1) : ℝ) - τ (m + k)) M (n - m) (fun k => ξ (m + k))
      (fun k _ => sub_nonneg.2 (NNReal.coe_le_coe.2 (hst _))) hM0
      (fun k _ => by
        have hYk : Measurable[𝓕 (τ (m + k + 1))] (Y (m + k)) :=
          (hmeas _).mono (h.mono _ _ (hs _) (hst _)) le_rfl
        have hYm : Measurable[𝓕 (τ (m + k + 1))] (Y m) := hmeas_m _ (by omega)
        exact (((h.measurable_increment_comp (hs _) (hst _) (hΛ _) hYk).const_smul
          (b (τ (m + k)) (τ (m + k + 1)))).sub
          ((h.measurable_increment_comp (hs _) (hst _) (hΛ _) hYm).const_smul
          (b (τ m) (τ n)))).stronglyMeasurable)
      (fun k _ => by simpa only [ENNReal.ofReal_natCast] using hξ _ (Nat.le_add_right m k))
      (fun k _ => hξc _ (Nat.le_add_right _ _))
      (fun k hk => by
        simpa only [Real.rpow_natCast] using hξq _ (Nat.le_add_right m k) (by omega))
    have hsum := sum_range_sub (fun k => (τ (m + k) : ℝ)) (n - m)
    simp only [← add_assoc, add_zero, hnm, ← hΔ] at hsum
    rw [hsum] at key
    simp only [hsumR, Real.rpow_natCast] at key
    refine key.2.trans (mul_le_mul_of_nonneg_right ?_ hΔq)
    rw [mul_assoc C (2 ^ (q - 1) * A * (B ^ q * C₁ + 1))]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have hstep : B ^ q * (A * C₁ * Δ ^ ((q : ℝ) / 2)) + η ^ q * A ≤
        A * (B ^ q * C₁ + 1) * (Δ ^ ((q : ℝ) / 2) + η ^ q) := by
      have h₁ : 0 ≤ A * Δ ^ ((q : ℝ) / 2) := mul_nonneg hA0 hΔq
      have h₂ : 0 ≤ B ^ q * C₁ * (A * η ^ q) := by positivity
      linear_combination h₁ + h₂
    refine (mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq ?_
    ring

/-- **The refinement estimate** along a subsequence of the times: the positions of the composition
over `τ ∘ σ` stay within `C (μ + η²)^{q/2}` (in `q`-th moment) of those over `τ`, when the coarse
steps are at most `μ` and the multipliers vary by at most `η` inside a coarse step. -/
theorem flowDriver_exists_subsequence_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a a', a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℕ → ℝ≥0) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)), Monotone τ →
      s₀ ≤ τ 0 → (∀ n, τ n ≤ Λ) → Measurable[𝓕 (τ 0)] (Y 0) →
      (∀ n ω, Y (n + 1) ω = flowStep V b (τ n) (τ (n + 1)) ω (Y n ω)) →
      ∀ (σ : ℕ → ℕ) (W : ℕ → Ω → EuclideanSpace ℝ (Fin d)), Monotone σ → W 0 = Y (σ 0) →
      (∀ k ω, W (k + 1) ω = flowStep V b (τ (σ k)) (τ (σ (k + 1))) ω (W k ω)) →
      ∀ (N : ℕ) (μ η : ℝ), 0 ≤ μ → 0 ≤ η → (∀ k < N, (τ (σ (k + 1)) : ℝ) - τ (σ k) ≤ μ) →
      (∀ k < N, ∀ i, σ k ≤ i → i < σ (k + 1) →
        |b (τ i) (τ (i + 1)) - b (τ (σ k)) (τ (σ (k + 1)))| ≤ η) →
      MemLp (fun ω => Y (σ N) ω - W N ω) q P ∧
        ∫ ω, ‖Y (σ N) ω - W N ω‖ ^ q ∂P ≤ C * (μ + η ^ 2) ^ ((q : ℝ) / 2) := by
  have hq0 : q ≠ 0 := by omega
  have h1q : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have h2q : (2 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
  obtain ⟨A₂, hA₂0, hA₂⟩ := h.exists_increment_moments 2
  obtain ⟨A, hA0, hA⟩ := h.exists_increment_moments q
  obtain ⟨C₂, hC₂0, hC₂⟩ := flowDriver_exists_block_le h hB0 hB hq
  set K : ℝ := max (B ^ 2 * A₂) (B ^ q * A) with hK
  obtain ⟨C, hC0, hC⟩ := flowDriver_condRecursion_le (q := (q : ℝ)) (by exact_mod_cast hq) K Λ
  refine ⟨C * (2 * C₂) * (Λ : ℝ) ^ ((q : ℝ) / 2), by positivity, ?_⟩
  intro τ Y hτ h0 hΛ hY0 hY σ W hσ hW0 hW N μ η hμ hη hmesh hbη
  have hmeas := flowDriver_measurable_position h hτ h0 hΛ hY0 hY
  have hc : Monotone (τ ∘ σ) := hτ.comp hσ
  have hs : ∀ k, s₀ ≤ τ (σ k) := fun k => h0.trans (hτ (Nat.zero_le _))
  have hst : ∀ k, τ (σ k) ≤ τ (σ (k + 1)) := fun k => hc k.le_succ
  have hWmeas : ∀ k, Measurable[𝓕 (τ (σ k))] (W k) :=
    flowDriver_measurable_position (τ := τ ∘ σ) h hc (hs 0) (fun _ => hΛ _) (hW0 ▸ hmeas (σ 0)) hW
  let ℱ : Filtration ℕ mΩ :=
    ⟨fun k => 𝓕 (τ (σ k)), fun i j hij => h.mono _ _ (hs _) (hc hij), fun _ => h.le _⟩
  let G (k : ℕ) (Z : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :=
    V (τ (σ (k + 1))) ω (Z ω) - V (τ (σ k)) ω (Z ω)
  let β (k : ℕ) := b (τ (σ k)) (τ (σ (k + 1)))
  let Z (k : ℕ) (ω : Ω) := Y (σ k) ω - W k ω
  let D (k : ℕ) (ω : Ω) := β k • (G k (Y (σ k)) ω - G k (W k) ω)
  let R (k : ℕ) (ω : Ω) := Y (σ (k + 1)) ω - Y (σ k) ω - β k • G k (Y (σ k)) ω
  have hG : ∀ k (X : Ω → EuclideanSpace ℝ (Fin d)), Measurable[𝓕 (τ (σ k))] X →
      MemLp (G k X) q P := fun k X hX =>
    (h.increment_at_adapted hq0 (hs k) (hst k) (hΛ _)
      (fun y => (hA _ _ (hs k) (hst k) (hΛ _) y y).1) hX).1
  have hR := fun k (hk : k < N) => hC₂ τ Y hτ h0 hΛ hY0 hY (σ k) (σ (k + 1)) (hσ k.le_succ) η hη
    (hbη k hk)
  have hrec : ∀ k ω, Z (k + 1) ω = Z k ω + (D k ω + R k ω) := fun k ω => by
    simp only [Z, D, R, G, β, hW, flowStep, smul_sub]
    abel
  have hD : ∀ k, MemLp (D k) q P := fun k =>
    ((hG k _ (hmeas _)).sub (hG k _ (hWmeas k))).const_smul (β k)
  have hZ : ∀ k ≤ N, MemLp (Z k) q P := fun k hk => by
    induction k with
    | zero =>
      have : Z 0 = 0 := funext fun ω => by simp [Z, hW0]
      exact this ▸ MemLp.zero
    | succ k ih =>
      rw [show Z (k + 1) = Z k + (D k + R k) from funext (hrec k)]
      exact (ih (by omega)).add ((hD k).add (hR k (by omega)).1)
  -- the conditional moments of the difference of the two coarse increments
  have hDp : ∀ k < N, ∀ (p : ℕ), p ≠ 0 → (p : ℝ≥0∞) ≤ q → ∀ A' : ℝ,
      (∀ x y : EuclideanSpace ℝ (Fin d), Integrable (fun ω =>
          ‖(V (τ (σ (k + 1))) ω x - V (τ (σ k)) ω x) -
            (V (τ (σ (k + 1))) ω y - V (τ (σ k)) ω y)‖ ^ p) P ∧
        ∫ ω, ‖(V (τ (σ (k + 1))) ω x - V (τ (σ k)) ω x) -
            (V (τ (σ (k + 1))) ω y - V (τ (σ k)) ω y)‖ ^ p ∂P ≤
          A' * ((τ (σ (k + 1)) - τ (σ k) : ℝ≥0) : ℝ) ^ ((p : ℝ) / 2) * ‖x - y‖ ^ p) →
      0 ≤ A' → B ^ p * A' ≤ K →
      P[fun ω => ‖D k ω‖ ^ p | 𝓕 (τ (σ k))] ≤ᵐ[P] fun ω =>
        K * ((τ (σ (k + 1)) : ℝ) - τ (σ k)) ^ ((p : ℝ) / 2) * ‖Z k ω‖ ^ p := by
    intro k hk p hp hpq A' hA' hA'0 hAK
    have hsub := h.increment_sub_at_adapted hp (hs k) (hst k) (hΛ _) hA' (hmeas _) (hWmeas k)
      (((hZ k hk.le).mono_exponent hpq).integrable_norm_pow hp)
    have hD' : (fun ω => ‖D k ω‖ ^ p) =
        |β k| ^ p • fun ω => ‖G k (Y (σ k)) ω - G k (W k) ω‖ ^ p :=
      funext fun ω => by
        simp only [D, norm_smul, mul_pow, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul]
    rw [hD']
    have hpos : 0 ≤ᵐ[P] P[fun ω => ‖G k (Y (σ k)) ω - G k (W k) ω‖ ^ p | 𝓕 (τ (σ k))] :=
      condExp_nonneg (ae_of_all _ fun ω => pow_nonneg (norm_nonneg _) _)
    filter_upwards [condExp_smul (μ := P) (|β k| ^ p)
      (fun ω => ‖G k (Y (σ k)) ω - G k (W k) ω‖ ^ p) (𝓕 (τ (σ k))), hsub.2.1, hpos]
      with ω e₁ e₂ e₃
    refine e₁.trans_le ?_
    rw [Pi.smul_apply, smul_eq_mul, ← NNReal.coe_sub (hst k)]
    set w := ((τ (σ (k + 1)) - τ (σ k) : ℝ≥0) : ℝ) ^ ((p : ℝ) / 2)
    have hw : 0 ≤ w := Real.rpow_nonneg (NNReal.coe_nonneg _) _
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hB _ _ (hst k) (hΛ _)) p) e₂ e₃
      (pow_nonneg hB0 _)).trans ?_
    have := mul_le_mul_of_nonneg_right hAK (mul_nonneg hw (pow_nonneg (norm_nonneg (Z k ω)) p))
    linear_combination this
  set M : ℝ := 2 * C₂ * (μ + η ^ 2) ^ ((q : ℝ) / 2) with hM
  have hμη : 0 ≤ μ + η ^ 2 := add_nonneg hμ (sq_nonneg _)
  have hRq : ∀ k < N, ∫ ω, ‖R k ω‖ ^ q ∂P ≤
      M * ((τ (σ (k + 1)) : ℝ) - τ (σ k)) ^ ((q : ℝ) / 2) := fun k hk => by
    refine (hR k hk).2.2.trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (hst k))) _))
    have h₁ : ((τ (σ (k + 1)) : ℝ) - τ (σ k)) ^ ((q : ℝ) / 2) ≤ (μ + η ^ 2) ^ ((q : ℝ) / 2) :=
      Real.rpow_le_rpow (sub_nonneg.2 (NNReal.coe_le_coe.2 (hst k)))
        ((hmesh k hk).trans (le_add_of_nonneg_right (sq_nonneg _))) (by positivity)
    have h₂ : η ^ q ≤ (μ + η ^ 2) ^ ((q : ℝ) / 2) := by
      have : η ^ q = (η ^ 2) ^ ((q : ℝ) / 2) := by
        rw [← Real.rpow_natCast_mul hη, ← Real.rpow_natCast]
        congr 1
        push_cast
        ring
      rw [this]
      exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left hμ) (by positivity)
    linear_combination C₂ * h₁ + C₂ * h₂
  have hsum : ∑ k ∈ range N, ((τ (σ (k + 1)) : ℝ) - τ (σ k)) =
      (τ (σ N) : ℝ) - τ (σ 0) := sum_range_sub (fun k => (τ (σ k) : ℝ)) N
  have hsumle : ∑ k ∈ range N, ((τ (σ (k + 1)) : ℝ) - τ (σ k)) ≤ Λ := by
    rw [hsum]
    exact (sub_le_self _ (NNReal.coe_nonneg _)).trans (NNReal.coe_le_coe.2 (hΛ _))
  have hsum0 : 0 ≤ ∑ k ∈ range N, ((τ (σ (k + 1)) : ℝ) - τ (σ k)) :=
    sum_nonneg fun k _ => sub_nonneg.2 (NNReal.coe_le_coe.2 (hst k))
  have key := hC P (F := EuclideanSpace ℝ (Fin d)) ℱ
    (fun k => (τ (σ (k + 1)) : ℝ) - τ (σ k)) (fun k => (τ (σ (k + 1)) : ℝ) - τ (σ k)) M N Z D R
    (fun k _ => sub_nonneg.2 (NNReal.coe_le_coe.2 (hst k))) hsumle
    (fun k _ => sub_nonneg.2 (NNReal.coe_le_coe.2 (hst k))) (by positivity)
    (fun ω => by simp [Z, hW0]) (fun k _ ω => hrec k ω)
    (fun k _ => ((hmeas (σ k)).fun_sub (hWmeas k)).stronglyMeasurable)
    (fun k _ => by simpa only [ENNReal.ofReal_natCast] using hD k)
    (fun k hk => by simpa only [ENNReal.ofReal_natCast] using (hR k hk).1)
    (fun k _ => by
      have h₁ := (hG k _ (hmeas (σ k))).integrable h1q
      have h₂ := (hG k _ (hWmeas k)).integrable h1q
      have hz : ∀ X : Ω → EuclideanSpace ℝ (Fin d), Measurable[𝓕 (τ (σ k))] X →
          P[G k X | 𝓕 (τ (σ k))] =ᵐ[P] 0 := fun X hX =>
        h.condExp_increment_at_adapted (hs k) (hst k) (hΛ _) hX ((hG k X hX).integrable h1q)
      filter_upwards [condExp_smul (μ := P) (β k) (G k (Y (σ k)) - G k (W k)) (𝓕 (τ (σ k))),
        condExp_sub h₁ h₂ (𝓕 (τ (σ k))), hz _ (hmeas _), hz _ (hWmeas k)] with ω e₁ e₂ e₃ e₄
      refine e₁.trans ?_
      rw [Pi.smul_apply, e₂, Pi.sub_apply, e₃, e₄]
      simp)
    (fun k hk => (hR k hk).2.1)
    (fun k hk => by
      refine (hDp k hk 2 two_ne_zero h2q A₂
        (fun x y => (hA₂ _ _ (hs k) (hst k) (hΛ _) x y).2) hA₂0 (le_max_left _ _)).trans
        (ae_of_all _ fun ω => le_of_eq ?_)
      norm_num)
    (fun k hk => by
      simpa only [Real.rpow_natCast] using hDp k hk q hq0 le_rfl A
        (fun x y => (hA _ _ (hs k) (hst k) (hΛ _) x y).2) hA0 (le_max_right _ _))
    (fun k hk => by simpa only [Real.rpow_natCast] using hRq k hk)
  simp only [ENNReal.ofReal_natCast, Real.rpow_natCast] at key
  refine ⟨key.1, key.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsum0 hsumle (by positivity))
    (by positivity)).trans_eq ?_
  rw [hM]
  ring

end MatrixChaos
