module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
import MatrixChaos.Common.CondRecursion.Gronwall
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space

/-! # Recursions with centred increments and a centred forcing

For `Z (k+1) = Z k + (D k + R k)`, `Z 0 = 0`, with `D k` and `R k` conditionally centred, `D k`
controlled by `Z k` and `R k` small in `L^q`, the `q`-th moment of `Z N` is of the order of the
forcing. With `D = 0` this is the moment inequality for sums of martingale differences. It is the
form of the conditional-moment Gronwall inequality used to compare Euler compositions
(`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace

namespace MatrixChaos

/-- A sum of powers `≥ 1` of nonnegative numbers is at most the power of the sum. -/
private theorem flowDriver_sum_rpow_le {p : ℝ} (hp : 1 ≤ p) (N : ℕ) {w : ℕ → ℝ}
    (hw : ∀ k < N, 0 ≤ w k) :
    ∑ k ∈ range N, w k ^ p ≤ (∑ k ∈ range N, w k) ^ p := by
  have h0 : ∀ k ∈ range N, 0 ≤ w k := fun k hk => hw k (mem_range.1 hk)
  have hS := sum_nonneg h0
  have hsplit : ∀ a : ℝ, 0 ≤ a → a ^ p = a * a ^ (p - 1) := fun a ha => by
    rw [mul_comm, ← Real.rpow_add_one' ha (by linarith), sub_add_cancel]
  rw [hsplit _ hS, sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [hsplit _ (h0 k hk)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (h0 k hk) (single_le_sum h0 hk) (by linarith)) (h0 k hk)

/-- The conditional square of an `L^q` variable, `q ≥ 2`, in `L^{q/2}`. -/
private theorem flowDriver_condExp_sq {Ω F : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup F] {m : MeasurableSpace Ω} {q : ℝ} (hq : 2 ≤ q)
    {R : Ω → F} (hR : MemLp R (ENNReal.ofReal q) P) :
    MemLp (fun ω => |P[fun ω => ‖R ω‖ ^ 2 | m] ω|) (ENNReal.ofReal (q / 2)) P ∧
      ∫ ω, |P[fun ω => ‖R ω‖ ^ 2 | m] ω| ^ (q / 2) ∂P ≤ ∫ ω, ‖R ω‖ ^ q ∂P := by
  have hq2 : 0 < q / 2 := by linarith
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / 2) := by
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ q / 2 by linarith)
  have hsq : MemLp (fun ω => ‖R ω‖ ^ 2) (ENNReal.ofReal (q / 2)) P := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_ofNat] using hR.norm_rpow_div 2
  have hc : MemLp (P[fun ω => ‖R ω‖ ^ 2 | m]) (ENNReal.ofReal (q / 2)) P := hsq.condExp h1
  refine ⟨hc.norm, ?_⟩
  have hle := eLpNorm_condExp_le_eLpNorm (μ := P) (m := m) (fun ω => ‖R ω‖ ^ 2) h1
  have hne : ENNReal.ofReal (q / 2) ≠ 0 := (ENNReal.ofReal_pos.2 hq2).ne'
  rw [hc.eLpNorm_eq_integral_rpow_norm hne ENNReal.ofReal_ne_top,
    hsq.eLpNorm_eq_integral_rpow_norm hne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq2.le] at hle
  have hpow : ∀ ω, ‖‖R ω‖ ^ 2‖ ^ (q / 2) = ‖R ω‖ ^ q := fun ω => by
    rw [norm_pow, norm_norm, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    ring_nf
  simp only [hpow, Real.norm_eq_abs (P[fun ω => ‖R ω‖ ^ 2 | m] _)] at hle
  have h0 : 0 ≤ ∫ ω, ‖R ω‖ ^ q ∂P :=
    integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
  rwa [ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg h0 _),
    Real.rpow_le_rpow_iff (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _) h0
      (inv_pos.2 hq2)] at hle

/-- **Recursion with centred increments and centred forcing.** The constant depends only on `q`,
`K` and `T`. -/
theorem flowDriver_condRecursion_le {q : ℝ} (hq : 2 ≤ q) (K T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] (𝓕 : Filtration ℕ mΩ) (δ w : ℕ → ℝ) (M : ℝ) (N : ℕ)
      (Z D R : ℕ → Ω → F),
      (∀ k < N, 0 ≤ δ k) → ∑ k ∈ range N, δ k ≤ T → (∀ k < N, 0 ≤ w k) → 0 ≤ M →
      (∀ ω, Z 0 ω = 0) → (∀ k < N, ∀ ω, Z (k + 1) ω = Z k ω + (D k ω + R k ω)) →
      (∀ k < N, StronglyMeasurable[𝓕 k] (Z k)) →
      (∀ k < N, MemLp (D k) (ENNReal.ofReal q) P) →
      (∀ k < N, MemLp (R k) (ENNReal.ofReal q) P) →
      (∀ k < N, P[D k | 𝓕 k] =ᵐ[P] 0) → (∀ k < N, P[R k | 𝓕 k] =ᵐ[P] 0) →
      (∀ k < N, P[fun ω => ‖D k ω‖ ^ 2 | 𝓕 k] ≤ᵐ[P] fun ω => K * δ k * ‖Z k ω‖ ^ 2) →
      (∀ k < N, P[fun ω => ‖D k ω‖ ^ q | 𝓕 k] ≤ᵐ[P]
        fun ω => K * δ k ^ (q / 2) * ‖Z k ω‖ ^ q) →
      (∀ k < N, ∫ ω, ‖R k ω‖ ^ q ∂P ≤ M * w k ^ (q / 2)) →
      MemLp (Z N) (ENNReal.ofReal q) P ∧
        ∫ ω, ‖Z N ω‖ ^ q ∂P ≤ C * M * (∑ k ∈ range N, w k) ^ (q / 2) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  set c : ℝ := 2 ^ (q - 1) with hc_def
  have hc2 : 2 ≤ c := by
    simpa using Real.rpow_le_rpow_of_exponent_le (one_le_two (α := ℝ))
      (show (1 : ℝ) ≤ q - 1 by linarith)
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨C, hC0, hC⟩ := integral_norm_rpow_condRecursion_le hq (c * max K 0) T
  refine ⟨C * (2 ^ (q / 2) + c), mul_nonneg hC0 (add_nonneg (by positivity) hc0), ?_⟩
  intro Ω mΩ P _ F _ _ _ 𝓕 δ w M N Z D R hδ hδT hw hM hZ0 hrec hZm hD hR hDc hRc hD2 hDq hRq
  borelize F
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := one_le_two.trans h2q
  have hp : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hint : ∀ {f : Ω → F}, MemLp f (ENNReal.ofReal q) P →
      Integrable (fun ω => ‖f ω‖ ^ q) P := fun hf => by
    simpa only [hp] using hf.integrable_norm_rpow'
  let γ (k : ℕ) (ω : Ω) : ℝ := 2 * |P[fun ω => ‖R k ω‖ ^ 2 | 𝓕 k] ω|
  let β (k : ℕ) (ω : Ω) : ℝ := c * |P[fun ω => ‖R k ω‖ ^ q | 𝓕 k] ω|
  have hZ0' : Z 0 = 0 := funext hZ0
  have h := hC P (F := F) 𝓕 δ N Z (fun k ω => D k ω + R k ω) (fun _ _ => 0) β γ hδ hδT hZm
    (hZ0' ▸ MemLp.zero) (fun k hk => (hD k hk).add (hR k hk)) hrec (fun _ _ _ => le_rfl)
    (fun _ _ _ => mul_nonneg hc0 (abs_nonneg _))
    (fun _ _ _ => mul_nonneg zero_le_two (abs_nonneg _)) (fun _ _ => MemLp.zero)
    (fun k _ => (integrable_condExp (m := 𝓕 k) (μ := P)
      (f := fun ω => ‖R k ω‖ ^ q)).norm.const_mul c)
    (fun k hk => (flowDriver_condExp_sq (m := 𝓕 k) hq (hR k hk)).1.const_mul 2) ?_ ?_ ?_
  rotate_left
  · -- the drift vanishes
    intro k hk
    have hZk : MemLp (Z k) (ENNReal.ofReal q) P := by
      have : ∀ n ≤ k, MemLp (Z n) (ENNReal.ofReal q) P := fun n hn => by
        induction n with
        | zero => exact hZ0' ▸ MemLp.zero
        | succ n ih =>
          rw [show Z (n + 1) = Z n + (D n + R n) from funext (hrec n (by omega))]
          exact (ih (by omega)).add ((hD n (by omega)).add (hR n (by omega)))
      exact this k le_rfl
    have hDR : Integrable (D k + R k) P := ((hD k hk).add (hR k hk)).integrable h1q
    have hin : Integrable (fun ω => ⟪Z k ω, D k ω + R k ω⟫) P :=
      ((hZk.mono_exponent h2q).norm.integrable_mul
          (((hD k hk).add (hR k hk)).mono_exponent h2q).norm).mono'
        ((hZk.aestronglyMeasurable).inner ((hD k hk).add (hR k hk)).aestronglyMeasurable)
        (ae_of_all _ fun ω => norm_inner_le_norm _ _)
    have hpull := condExp_bilin_of_stronglyMeasurable_left (μ := P) (innerSL ℝ) (hZm k hk) hin hDR
    filter_upwards [hpull, condExp_add (m := 𝓕 k) ((hD k hk).integrable h1q)
      ((hR k hk).integrable h1q), hDc k hk, hRc k hk] with ω h₁ h₂ h₃ h₄
    refine le_of_eq_of_le h₁ ?_
    change innerSL ℝ (Z k ω) (P[D k + R k | 𝓕 k] ω) ≤ _
    rw [h₂, Pi.add_apply, h₃, h₄]
    simp only [Pi.zero_apply, add_zero, map_zero, mul_zero]
    have := hδ k hk
    positivity
  · -- the second moment
    intro k hk
    have hDsq : Integrable (fun ω => ‖D k ω‖ ^ 2) P :=
      ((hD k hk).mono_exponent h2q).integrable_norm_pow two_ne_zero
    have hRsq : Integrable (fun ω => ‖R k ω‖ ^ 2) P :=
      ((hR k hk).mono_exponent h2q).integrable_norm_pow two_ne_zero
    have hsum : Integrable (fun ω => ‖D k ω + R k ω‖ ^ 2) P :=
      (((hD k hk).add (hR k hk)).mono_exponent h2q).integrable_norm_pow two_ne_zero
    have hmono := condExp_mono (m := 𝓕 k) hsum ((hDsq.add hRsq).const_mul 2)
      (ae_of_all _ fun ω => (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        add_sq_le)
    filter_upwards [hmono, condExp_smul (μ := P) (2 : ℝ)
      ((fun ω => ‖D k ω‖ ^ 2) + fun ω => ‖R k ω‖ ^ 2) (𝓕 k),
      condExp_add (m := 𝓕 k) hDsq hRsq, hD2 k hk] with ω h₁ h₂ h₃ h₄
    refine h₁.trans (h₂.trans_le ?_)
    rw [Pi.smul_apply, h₃, Pi.add_apply, smul_eq_mul]
    have hK : K * δ k * ‖Z k ω‖ ^ 2 ≤ max K 0 * δ k * ‖Z k ω‖ ^ 2 := by
      have := hδ k hk
      gcongr
      exact le_max_left _ _
    have h0 : 0 ≤ max K 0 * δ k * ‖Z k ω‖ ^ 2 := by
      have := hδ k hk
      positivity
    dsimp only [γ]
    linear_combination 2 * (h₄.trans hK) + mul_le_mul_of_nonneg_right hc2 h0 +
      2 * le_abs_self (P[fun ω => ‖R k ω‖ ^ 2 | 𝓕 k] ω)
  · -- the `q`-th moment
    intro k hk
    have hmono := condExp_mono (m := 𝓕 k) (hint ((hD k hk).add (hR k hk)))
      (((hint (hD k hk)).add (hint (hR k hk))).const_mul c) (ae_of_all _ fun ω => by
        refine (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (D k ω) (R k ω)) hq0.le).trans ?_
        exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ‖D k ω‖₊ ‖R k ω‖₊ hq1)
    filter_upwards [hmono, condExp_smul (μ := P) c
      ((fun ω => ‖D k ω‖ ^ q) + fun ω => ‖R k ω‖ ^ q) (𝓕 k),
      condExp_add (m := 𝓕 k) (hint (hD k hk)) (hint (hR k hk)), hDq k hk] with ω h₁ h₂ h₃ h₄
    refine h₁.trans (h₂.trans_le ?_)
    rw [Pi.smul_apply, h₃, Pi.add_apply, smul_eq_mul]
    have hK : K * δ k ^ (q / 2) * ‖Z k ω‖ ^ q ≤ max K 0 * δ k ^ (q / 2) * ‖Z k ω‖ ^ q := by
      have := Real.rpow_nonneg (hδ k hk) (q / 2)
      have := Real.rpow_nonneg (norm_nonneg (Z k ω)) q
      gcongr
      exact le_max_left _ _
    dsimp only [β]
    linear_combination c * (h₄.trans hK) +
      mul_le_mul_of_nonneg_left (le_abs_self (P[fun ω => ‖R k ω‖ ^ q | 𝓕 k] ω)) hc0
  refine ⟨h.1, h.2.trans ?_⟩
  set S := ∑ k ∈ range N, w k
  have hS : 0 ≤ S := sum_nonneg fun k hk => hw k (mem_range.1 hk)
  have hγ : (∑ k ∈ range N, (∫ ω, γ k ω ^ (q / 2) ∂P) ^ (2 / q)) ^ (q / 2) ≤
      2 ^ (q / 2) * M * S ^ (q / 2) := by
    have hone : ∀ k ∈ range N, (∫ ω, γ k ω ^ (q / 2) ∂P) ^ (2 / q) ≤
        2 * M ^ (2 / q) * w k := fun k hk => by
      have hk' := mem_range.1 hk
      have hle : ∫ ω, γ k ω ^ (q / 2) ∂P ≤ 2 ^ (q / 2) * (M * w k ^ (q / 2)) := by
        simp only [γ, Real.mul_rpow zero_le_two (abs_nonneg _)]
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          ((flowDriver_condExp_sq (m := 𝓕 k) hq (hR k hk')).2.trans (hRq k hk')) (by positivity)
      have he : q / 2 * (2 / q) = 1 := by field_simp
      refine (Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg
        (mul_nonneg zero_le_two (abs_nonneg _)) _) hle (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (mul_nonneg hM (Real.rpow_nonneg (hw k hk') _)),
        Real.mul_rpow hM (Real.rpow_nonneg (hw k hk') _), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul (hw k hk'), he, Real.rpow_one, Real.rpow_one, mul_assoc]
    have he : 2 / q * (q / 2) = 1 := by field_simp
    refine (Real.rpow_le_rpow (sum_nonneg fun k _ => Real.rpow_nonneg (integral_nonneg fun ω =>
      Real.rpow_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) _) _)
      ((sum_le_sum hone).trans_eq (mul_sum _ _ _).symm) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hS, Real.mul_rpow zero_le_two (Real.rpow_nonneg hM _),
      ← Real.rpow_mul hM, he, Real.rpow_one]
  have hβ : ∑ k ∈ range N, ∫ ω, β k ω ∂P ≤ c * M * S ^ (q / 2) := by
    have hone : ∀ k ∈ range N, ∫ ω, β k ω ∂P ≤ c * M * w k ^ (q / 2) := fun k hk => by
      have hk' := mem_range.1 hk
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((integral_norm_condExp_le (μ := P) (m := 𝓕 k) (fun ω => ‖R k ω‖ ^ q)).trans (by
          simp only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact hRq k hk')) hc0
    refine (sum_le_sum hone).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (flowDriver_sum_rpow_le (by linarith) N hw)
      (mul_nonneg hc0 hM)
  simp only [hZ0, norm_zero, Real.zero_rpow hq0.ne', integral_zero, one_div,
    Real.zero_rpow (inv_ne_zero hq0.ne'), sum_const_zero, zero_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add hγ hβ) hC0).trans_eq (by ring)

/-- Moments of a sum of martingale differences: the case `D = 0` of the recursion. -/
theorem flowDriver_martingaleSum_le {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] (𝓕 : Filtration ℕ mΩ) (w : ℕ → ℝ) (M : ℝ) (N : ℕ) (ξ : ℕ → Ω → F),
      (∀ k < N, 0 ≤ w k) → 0 ≤ M → (∀ k < N, StronglyMeasurable[𝓕 (k + 1)] (ξ k)) →
      (∀ k < N, MemLp (ξ k) (ENNReal.ofReal q) P) → (∀ k < N, P[ξ k | 𝓕 k] =ᵐ[P] 0) →
      (∀ k < N, ∫ ω, ‖ξ k ω‖ ^ q ∂P ≤ M * w k ^ (q / 2)) →
      MemLp (fun ω => ∑ k ∈ range N, ξ k ω) (ENNReal.ofReal q) P ∧
        ∫ ω, ‖∑ k ∈ range N, ξ k ω‖ ^ q ∂P ≤ C * M * (∑ k ∈ range N, w k) ^ (q / 2) := by
  obtain ⟨C, hC0, hC⟩ := flowDriver_condRecursion_le hq 0 0
  refine ⟨C, hC0, ?_⟩
  intro Ω mΩ P _ F _ _ _ 𝓕 w M N ξ hw hM hm hξ hc hξq
  have hzero : ∀ k, P[fun _ : Ω => (0 : ℝ) | 𝓕 k] ≤ᵐ[P] fun _ => 0 := fun k =>
    (condExp_const (μ := P) (𝓕.le k) (0 : ℝ)).le.eventuallyLE
  refine hC P (F := F) 𝓕 (fun _ => 0) w M N (fun k ω => ∑ j ∈ range k, ξ j ω) (fun _ _ => 0) ξ
    (fun _ _ => le_rfl) (by simp) hw hM (fun _ => by simp)
    (fun k _ ω => by rw [sum_range_succ, zero_add])
    (fun k hk => Finset.stronglyMeasurable_fun_sum _ fun j hj =>
      (hm j ((mem_range.1 hj).trans hk)).mono (𝓕.mono (Nat.succ_le_of_lt (mem_range.1 hj))))
    (fun _ _ => MemLp.zero) hξ (fun _ _ => (condExp_zero (E := F)).eventuallyEq) hc
    (fun k _ => ?_) (fun k _ => ?_) hξq
  · simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      using hzero k
  · simpa only [norm_zero, Real.zero_rpow (show q ≠ 0 by linarith), zero_mul] using hzero k

end MatrixChaos
