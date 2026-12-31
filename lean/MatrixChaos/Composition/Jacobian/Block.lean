module

public import MatrixChaos.Composition.Driver.Basic
public import MatrixChaos.Composition.Driver.Euler
import MatrixChaos.Composition.Kunita.Back.Jac.Euler
import MatrixChaos.Composition.Kunita.Back.Jac.Fderiv
import MatrixChaos.Composition.L2.Refinement
import MatrixChaos.Composition.Moments.Jacobian
import MatrixChaos.Composition.Moments.Steps

/-! # The Jacobian block error of the Euler scheme

The analogue for the derivative of `flowDriver_exists_block_le`: for the Euler composition `F` along
times `τ 0 ≤ … ≤ τ N`, the Jacobian in a direction `v` differs from the one-step expression
`v + b (τ 0) (τ N) D(V_{τ N} - V_{τ 0})(x) v` by `R` with
`E ‖R‖² ≤ C (Δ + η²) Δ ‖v‖²`, `Δ = τ N - τ 0`, when the multipliers `b (τ k) (τ (k+1))` differ from
`b (τ 0) (τ N)` by at most `η`. By the exact Jacobian equation `fderiv_flowEuler_map_range_sub_eq_sum`
the error is the sum of three drift sums, each bounded by
`IsFlowDriver.exists_integral_norm_sum_fderiv_sq_le` or `exists_integral_norm_sum_fderiv_sub_sq_le`
(`sections/07-pf-composition.tex:3`; the Jacobian step of Proposition 3.3(ii)).
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {b : ℝ≥0 → ℝ≥0 → ℝ}

omit [MeasurableSpace Ω] in
/-- The derivative of the increment over `[τ 0, τ N]` is the sum of those over the steps. -/
private theorem fderiv_increment_eq_sum (hV : ∀ u ω, Differentiable ℝ (V u ω)) (τ : ℕ → ℝ≥0)
    (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z => V (τ N) ω z - V (τ 0) ω z) x =
      ∑ k ∈ range N, fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x := by
  have e : (fun z => V (τ N) ω z - V (τ 0) ω z) =
      fun z => ∑ k ∈ range N, (V (τ (k + 1)) ω z - V (τ k) ω z) := funext fun z =>
    (sum_range_sub (fun k => V (τ k) ω z) N).symm
  rw [e]
  exact fderiv_fun_sum fun k _ => ((hV _ _).sub (hV _ _)) x

/-- **The Jacobian block error of the Euler scheme.** -/
theorem IsFlowDriver.exists_fderiv_flowEuler_block_le [IsProbabilityMeasure P]
    (h : IsFlowDriver P 𝓕 s₀ Λ V) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a a', a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (τ : ℕ → ℝ≥0), Monotone τ → s₀ ≤ τ 0 → (∀ n, τ n ≤ Λ) →
      ∀ η : ℝ, 0 ≤ η → (∀ k < N, |b (τ k) (τ (k + 1)) - b (τ 0) (τ N)| ≤ η) →
      ∀ x v : EuclideanSpace ℝ (Fin d),
      let R := fun ω => fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x v - v -
        b (τ 0) (τ N) • fderiv ℝ (fun z => V (τ N) ω z - V (τ 0) ω z) x v
      MemLp R 2 P ∧ ∫ ω, ‖R ω‖ ^ 2 ∂P ≤
        C * (((τ N : ℝ) - τ 0) + η ^ 2) * ((τ N : ℝ) - τ 0) * ‖v‖ ^ 2 := by
  obtain ⟨A, hA0, hA⟩ := h.exists_integral_norm_sum_fderiv_sq_le
  obtain ⟨A', hA'0, hA'⟩ := h.exists_integral_norm_sum_fderiv_sub_sq_le
  obtain ⟨C₁, hC₁⟩ := h.exists_moment_fderiv_flowEuler_sub_one_le B (q := 2) le_rfl
  obtain ⟨C₂, hC₂0, hC₂⟩ := flowDriver_exists_position_sub_le h hB0 hB (q := 2) le_rfl
  set C₁' := max C₁ 0 with hC₁'
  have hC₁'0 : 0 ≤ C₁' := le_max_right _ _
  refine ⟨3 * (A * B ^ 2 * C₁' + A' * B ^ 2 * C₂ + A), by positivity, ?_⟩
  intro N τ hτ h0 hΛ η hη hbη x v R
  have hV : ∀ u ω, Differentiable ℝ (V u ω) := fun u ω =>
    (h.smooth u ω).differentiable (by norm_num)
  have hst : ∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ := fun k _ =>
    ⟨h0.trans (hτ (Nat.zero_le _)), hτ k.le_succ, hΛ _⟩
  set Δ : ℝ := (τ N : ℝ) - τ 0 with hΔ
  have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (NNReal.coe_le_coe.2 (hτ (Nat.zero_le _)))
  let X (k : ℕ) (ω : Ω) := flowEuler V b ((List.range (k + 1)).map τ) ω x
  let Z (k : ℕ) (ω : Ω) := fderiv ℝ (flowEuler V b ((List.range (k + 1)).map τ) ω) x v
  let D (k : ℕ) (ω : Ω) := fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z)
  let β (k : ℕ) := b (τ k) (τ (k + 1))
  have hβ (k : ℕ) (hk : k < N) : |β k| ≤ B := hB _ _ (hst k hk).2.1 (hst k hk).2.2
  have hXm := h.measurable_flowEuler_steps (b := b) hst x
  have hZm := h.measurable_fderiv_flowEuler_steps (b := b) hst x v
  have hδ : ∑ k ∈ range N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) ≤ Δ := by
    have := flowEuler_sum_steps_le (s := τ 0) (t := τ N) (N := N) (τ := τ) fun k hk =>
      ⟨hτ (Nat.zero_le _), hτ k.le_succ, hτ (Nat.succ_le_of_lt hk)⟩
    rwa [NNReal.coe_sub (hτ (Nat.zero_le _))] at this
  -- moments of the position and of the Jacobian along the grid
  have hXmom (k : ℕ) (hk : k ≤ N) : MemLp (fun ω => X k ω - x) 2 P ∧
      ∫ ω, ‖X k ω - x‖ ^ 2 ∂P ≤ C₂ * Δ := by
    have := hC₂ τ (fun k ω => X k ω) hτ h0 hΛ measurable_const
      (fun n ω => congrFun (flowEuler_map_range_succ (b := b) (V := V) τ n ω) x) 0 k (Nat.zero_le _)
    have e : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [e, Real.rpow_one] at this
    refine ⟨this.1, this.2.trans (mul_le_mul_of_nonneg_left ?_ hC₂0)⟩
    exact sub_le_sub (NNReal.coe_le_coe.2 (hτ hk)) le_rfl
  have hZmom (k : ℕ) (hk : k ≤ N) : MemLp (fun ω => Z k ω - v) 2 P ∧
      ∫ ω, ‖Z k ω - v‖ ^ 2 ∂P ≤ C₁' * Δ * ‖v‖ ^ 2 := by
    have hπ : ((List.range (k + 1)).map τ).Pairwise (· ≤ ·) :=
      List.pairwise_map.2 (List.pairwise_lt_range.imp fun hab => hτ hab.le)
    obtain ⟨hI, hint⟩ := hC₁ b (fun a a' _ => hB a a') _ hπ (τ 0) (τ N) h0 (hΛ _)
      (fun u hu => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
        exact ⟨hτ (Nat.zero_le _), hτ ((Nat.lt_succ_iff.1 (List.mem_range.1 hi)).trans hk)⟩) x
    have e : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [e, Real.rpow_one, NNReal.coe_sub (hτ (Nat.zero_le _))] at hint
    have hle (ω : Ω) : ‖Z k ω - v‖ ^ 2 ≤
        ‖fderiv ℝ (flowEuler V b ((List.range (k + 1)).map τ) ω) x - 1‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa [Z] using (fderiv ℝ (flowEuler V b ((List.range (k + 1)).map τ) ω) x - 1).le_opNorm v
    have hmeas : Measurable fun ω => Z k ω - v := ((hZm k hk).sub_const v).mono (h.le _) le_rfl
    have hI' : Integrable (fun ω => ‖Z k ω - v‖ ^ 2) P :=
      (hI.mul_const (‖v‖ ^ 2)).mono' (hmeas.norm.pow_const 2).aestronglyMeasurable
        (.of_forall fun ω => by simpa using hle ω)
    refine ⟨(memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 hI', ?_⟩
    refine (integral_mono hI' (hI.mul_const _) hle).trans ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hint.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hΔ0)) (by positivity)
  have hsumb (M : ℝ) (f : ℕ → ℝ) (hf : ∀ k < N, f k ≤ M) (hM : 0 ≤ M) :
      ∑ k ∈ range N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) * f k ≤ Δ * M :=
    calc _ ≤ ∑ k ∈ range N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) * M :=
          sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hf k (mem_range.1 hk)) (NNReal.coe_nonneg _)
      _ = (∑ k ∈ range N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ)) * M := (sum_mul ..).symm
      _ ≤ Δ * M := mul_le_mul_of_nonneg_right hδ hM
  let r₁ (k : ℕ) (ω : Ω) := β k • (Z k ω - v)
  let r₂ (k : ℕ) (_ : Ω) := β k • v
  let r₃ (k : ℕ) (_ : Ω) := (β k - b (τ 0) (τ N)) • v
  have hS1 := hA hst X r₁ (fun k hk => hXm k hk.le)
    (fun k hk => ((hZm k hk.le).sub_const v).const_smul (β k))
    (fun k hk => (hZmom k hk.le).1.const_smul (β k))
  have hS2 := hA' hst X (fun _ _ => x) r₂ (fun k hk => hXm k hk.le) (fun _ _ => measurable_const)
    (fun _ _ => measurable_const) (fun k hk =>
      ((hXmom k hk.le).1.integrable_norm_pow two_ne_zero).const_mul (‖β k • v‖ ^ 2))
  have hS3 := hA hst (fun _ _ => x) r₃ (fun _ _ => measurable_const) (fun _ _ => measurable_const)
    (fun k _ => memLp_const _)
  have hw : 0 ≤ ‖v‖ ^ 2 := by positivity
  have hb2 (k : ℕ) (hk : k < N) : ‖β k‖ ^ 2 ≤ B ^ 2 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hβ k hk) 2
  have hI1 : ∑ k ∈ range N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) * ∫ ω, ‖r₁ k ω‖ ^ 2 ∂P ≤
      Δ * (B ^ 2 * (C₁' * Δ * ‖v‖ ^ 2)) :=
    hsumb _ _ (fun k hk => by
      simp only [r₁, norm_smul, mul_pow]
      rw [integral_const_mul]
      exact mul_le_mul (hb2 k hk) (hZmom k hk.le).2 (integral_nonneg fun _ => by positivity)
        (by positivity)) (by positivity)
  have hI2 : ∑ k ∈ range N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) *
      ∫ ω, ‖r₂ k ω‖ ^ 2 * ‖X k ω - x‖ ^ 2 ∂P ≤ Δ * (B ^ 2 * ‖v‖ ^ 2 * (C₂ * Δ)) :=
    hsumb _ _ (fun k hk => by
      simp only [r₂, norm_smul, mul_pow]
      rw [integral_const_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hb2 k hk) hw) (hXmom k hk.le).2
        (integral_nonneg fun _ => by positivity) (by positivity)) (by positivity)
  have hI3 : ∑ k ∈ range N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) * ∫ ω, ‖r₃ k ω‖ ^ 2 ∂P ≤
      Δ * (η ^ 2 * ‖v‖ ^ 2) :=
    hsumb _ _ (fun k hk => by
      simp only [r₃, norm_smul, mul_pow, integral_const, probReal_univ, one_smul]
      refine mul_le_mul_of_nonneg_right ?_ hw
      rw [Real.norm_eq_abs, sq_abs]
      exact sq_le_sq' (abs_le.1 (hbη k hk)).1 (abs_le.1 (hbη k hk)).2) (by positivity)
  let T₁ (ω : Ω) := ∑ k ∈ range N, D k ω (X k ω) (r₁ k ω)
  let T₂ (ω : Ω) := ∑ k ∈ range N, (D k ω (X k ω) - D k ω x) (r₂ k ω)
  let T₃ (ω : Ω) := ∑ k ∈ range N, D k ω x (r₃ k ω)
  have hR (ω : Ω) : R ω = T₁ ω + T₂ ω + T₃ ω := by
    have e1 := fderiv_flowEuler_map_range_sub_eq_sum (b := b) hV τ ω x v N
    have e2 := congrArg (fun L => L v) (fderiv_increment_eq_sum hV τ N ω x)
    simp only [_root_.sum_apply] at e2
    simp only [R, T₁, T₂, T₃]
    rw [e2, e1, smul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [r₁, r₂, r₃, D, X, Z, β, map_smul, map_sub, _root_.sub_apply,
      sub_smul, smul_sub]
    abel
  have hRe : R = fun ω => T₁ ω + T₂ ω + T₃ ω := funext hR
  have hmem : MemLp R 2 P := by
    rw [hRe]
    exact (hS1.1.add hS2.1).add hS3.1
  refine ⟨hmem, ?_⟩
  have hint (f : Ω → EuclideanSpace ℝ (Fin d)) (hf : MemLp f 2 P) :
      Integrable (fun ω => ‖f ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hpt (ω : Ω) : ‖R ω‖ ^ 2 ≤ 3 * (‖T₁ ω‖ ^ 2 + ‖T₂ ω‖ ^ 2 + ‖T₃ ω‖ ^ 2) := by
    rw [hR ω]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := _) (b := _) (c := _)) 2).trans ?_
    nlinarith [sq_nonneg (‖T₁ ω‖ - ‖T₂ ω‖), sq_nonneg (‖T₂ ω‖ - ‖T₃ ω‖),
      sq_nonneg (‖T₁ ω‖ - ‖T₃ ω‖)]
  have hi1 : Integrable (fun ω => ‖T₁ ω‖ ^ 2) P := hint _ hS1.1
  have hi2 : Integrable (fun ω => ‖T₂ ω‖ ^ 2) P := hint _ hS2.1
  have hi3 : Integrable (fun ω => ‖T₃ ω‖ ^ 2) P := hint _ hS3.1
  have hi12 : Integrable (fun ω => ‖T₁ ω‖ ^ 2 + ‖T₂ ω‖ ^ 2) P := hi1.add hi2
  have hi123 : Integrable (fun ω => ‖T₁ ω‖ ^ 2 + ‖T₂ ω‖ ^ 2 + ‖T₃ ω‖ ^ 2) P := hi12.add hi3
  refine (integral_mono (hint R hmem) (hi123.const_mul 3) hpt).trans ?_
  rw [integral_const_mul, integral_add hi12 hi3, integral_add hi1 hi2]
  have b1 := hS1.2.trans (mul_le_mul_of_nonneg_left hI1 hA0)
  have b2 := hS2.2.trans (mul_le_mul_of_nonneg_left hI2 hA'0)
  have b3 := hS3.2.trans (mul_le_mul_of_nonneg_left hI3 hA0)
  have hT1 : Δ * Δ * ‖v‖ ^ 2 ≤ (Δ + η ^ 2) * Δ * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg η]) hΔ0) hw
  have hT3 : η ^ 2 * Δ * ‖v‖ ^ 2 ≤ (Δ + η ^ 2) * Δ * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg η]) hΔ0) hw
  have c1 := mul_le_mul_of_nonneg_left hT1 (show 0 ≤ A * B ^ 2 * C₁' by positivity)
  have c2 := mul_le_mul_of_nonneg_left hT1 (show 0 ≤ A' * B ^ 2 * C₂ by positivity)
  have c3 := mul_le_mul_of_nonneg_left hT3 hA0
  nlinarith [c1, c2, c3, b1, b2, b3]

end MatrixChaos
