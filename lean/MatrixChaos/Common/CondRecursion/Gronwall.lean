module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
import MatrixChaos.Common.CondRecursion.Step

/-! # An `L^q` Gronwall inequality for recursions with conditional moment bounds

For `Z (k+1) = Z k + Δ k` in a finite-dimensional inner-product space, bounds on the conditional
drift, second moment and `q`-th moment of the increments give a bound on `E‖Z N‖^q`, with a
constant depending only on `q`, the multiplier `K` and the total time `T`. -/

public section

open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace

namespace MatrixChaos

/-- Discrete Gronwall for the scalar recursion of the `q`-th moments, closed by Young's
inequality applied to the largest moment. -/
private theorem condRecursion_gronwall {q c T : ℝ} (hq : 2 ≤ q) (hc : 0 ≤ c) (N : ℕ)
    {δ M a g b : ℕ → ℝ} (hδ : ∀ k < N, 0 ≤ δ k) (hT : ∑ k ∈ range N, δ k ≤ T)
    (hM : ∀ k, 0 ≤ M k) (ha : ∀ k, k < N → 0 ≤ a k) (hg : ∀ k, k < N → 0 ≤ g k)
    (hb : ∀ k, k < N → 0 ≤ b k)
    (hstep : ∀ k < N, M (k + 1) ≤ M k + c * (δ k * M k + M k ^ ((q - 1) / q) * a k +
      M k ^ ((q - 2) / q) * g k + b k)) :
    M N ≤ (3 * (Real.exp (c * T) * (c + 1)) + (3 * (Real.exp (c * T) * (c + 1))) ^ q +
        (3 * (Real.exp (c * T) * (c + 1))) ^ (q / 2)) *
      (M 0 + (∑ k ∈ range N, a k) ^ q + (∑ k ∈ range N, g k) ^ (q / 2) +
        ∑ k ∈ range N, b k) := by
  have hq0 : 0 < q := by linarith
  set D := Real.exp (c * T) * (c + 1) with hD_def
  have hD : 0 ≤ D := mul_nonneg (Real.exp_nonneg _) (by linarith)
  set A := ∑ k ∈ range N, a k
  set G := ∑ k ∈ range N, g k
  set B := ∑ k ∈ range N, b k
  have hA : 0 ≤ A := sum_nonneg fun k hk => ha k (mem_range.mp hk)
  have hG : 0 ≤ G := sum_nonneg fun k hk => hg k (mem_range.mp hk)
  have hB : 0 ≤ B := sum_nonneg fun k hk => hb k (mem_range.mp hk)
  have hne : (range (N + 1)).Nonempty := ⟨0, mem_range.mpr N.succ_pos⟩
  set U := (range (N + 1)).sup' hne M with hU_def
  have hMU (k : ℕ) (hk : k ≤ N) : M k ≤ U := le_sup' M (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hU : 0 ≤ U := (hM 0).trans (hMU 0 N.zero_le)
  set u := U ^ ((q - 1) / q)
  set v := U ^ ((q - 2) / q)
  have hu : 0 ≤ u := Real.rpow_nonneg hU _
  have hv : 0 ≤ v := Real.rpow_nonneg hU _
  let r (k : ℕ) : ℝ := u * a k + v * g k + b k
  have hr (k : ℕ) (hk : k < N) : 0 ≤ r k :=
    add_nonneg (add_nonneg (mul_nonneg hu (ha k hk)) (mul_nonneg hv (hg k hk))) (hb k hk)
  have hind (n : ℕ) (hn : n ≤ N) :
      M n ≤ Real.exp (c * ∑ k ∈ range n, δ k) * (M 0 + c * ∑ k ∈ range n, r k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hnN : n < N := hn
      have hδn := hδ n hnN
      have hmono : M n ^ ((q - 1) / q) * a n + M n ^ ((q - 2) / q) * g n + b n ≤ r n := by
        refine add_le_add (add_le_add ?_ ?_) le_rfl
        · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hM n) (hMU n hnN.le)
            (div_nonneg (by linarith) hq0.le)) (ha n hnN)
        · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hM n) (hMU n hnN.le)
            (div_nonneg (by linarith) hq0.le)) (hg n hnN)
      have hexp : 1 ≤ Real.exp (c * ∑ k ∈ range (n + 1), δ k) :=
        Real.one_le_exp (mul_nonneg hc (sum_nonneg fun k hk =>
          hδ k ((mem_range.mp hk).trans_le hn)))
      calc M (n + 1) ≤ (1 + c * δ n) * M n + c * r n := by
            linear_combination hstep n hnN + mul_le_mul_of_nonneg_left hmono hc
        _ ≤ Real.exp (c * δ n) *
              (Real.exp (c * ∑ k ∈ range n, δ k) * (M 0 + c * ∑ k ∈ range n, r k)) +
            Real.exp (c * ∑ k ∈ range (n + 1), δ k) * (c * r n) := by
          refine add_le_add (mul_le_mul ?_ (ih hnN.le) (hM n) (Real.exp_nonneg _))
            (le_mul_of_one_le_left (mul_nonneg hc (hr n hnN)) hexp)
          rw [add_comm]
          exact Real.add_one_le_exp _
        _ = _ := by
          rw [sum_range_succ δ, sum_range_succ r, mul_add c (∑ k ∈ range n, δ k), Real.exp_add]
          ring
  have hUD : U ≤ D * (M 0 + B) + D * (u * A) + D * (v * G) := by
    rw [hU_def]
    refine sup'_le hne M fun n hn => ?_
    have hn' : n ≤ N := Nat.le_of_lt_succ (mem_range.mp hn)
    have hsub : range n ⊆ range N := range_mono hn'
    have hsum : ∑ k ∈ range n, r k ≤ u * A + v * G + B := by
      refine (sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hr k (mem_range.mp hk)).trans_eq ?_
      simp only [r, sum_add_distrib, ← mul_sum, A, G, B]
    have hX : 0 ≤ u * A + v * G + B :=
      add_nonneg (add_nonneg (mul_nonneg hu hA) (mul_nonneg hv hG)) hB
    have hexp : Real.exp (c * ∑ k ∈ range n, δ k) ≤ Real.exp (c * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hsub
        fun k hk _ => hδ k (mem_range.mp hk)).trans hT) hc)
    have h0 : 0 ≤ M 0 + c * ∑ k ∈ range n, r k :=
      add_nonneg (hM 0) (mul_nonneg hc
        (sum_nonneg fun k hk => hr k ((mem_range.mp hk).trans_le hn')))
    have hlin : M 0 + c * ∑ k ∈ range n, r k ≤ (c + 1) * (M 0 + (u * A + v * G + B)) := by
      linear_combination mul_le_mul_of_nonneg_left hsum hc + mul_nonneg hc (hM 0) + hX
    refine (hind n hn').trans ((mul_le_mul hexp hlin h0 (Real.exp_nonneg _)).trans_eq ?_)
    rw [hD_def]
    ring
  -- Young's inequality: one of the three terms carries a third of the largest moment.
  set Y := U ^ q⁻¹
  have hY : 0 ≤ Y := Real.rpow_nonneg hU _
  have hYq : Y ^ q = U := Real.rpow_inv_rpow hU hq0.ne'
  have hYu : Y ^ (q - 1) = u := by
    rw [← Real.rpow_mul hU, inv_mul_eq_div]
  have hYv : Y ^ (q - 2) = v := by
    rw [← Real.rpow_mul hU, inv_mul_eq_div]
  have h3 : 0 ≤ 3 * D := by positivity
  have hfin : U ≤ 3 * D * (M 0 + B) + (3 * D) ^ q * A ^ q + (3 * D) ^ (q / 2) * G ^ (q / 2) := by
    have h₁ : 0 ≤ 3 * D * (M 0 + B) := mul_nonneg h3 (add_nonneg (hM 0) hB)
    have h₂ : 0 ≤ (3 * D) ^ q * A ^ q :=
      mul_nonneg (Real.rpow_nonneg h3 _) (Real.rpow_nonneg hA _)
    have h₃ : 0 ≤ (3 * D) ^ (q / 2) * G ^ (q / 2) :=
      mul_nonneg (Real.rpow_nonneg h3 _) (Real.rpow_nonneg hG _)
    rcases hU.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact add_nonneg (add_nonneg h₁ h₂) h₃
    have hYpos : 0 < Y := Real.rpow_pos_of_pos hpos _
    obtain h | h | h : U ≤ 3 * D * (M 0 + B) ∨ U ≤ 3 * D * (u * A) ∨ U ≤ 3 * D * (v * G) := by
      by_contra! h
      linarith only [h.1, h.2.1, h.2.2, hUD]
    · linarith only [h, h₂, h₃]
    · have hsplit : U = u * Y := by
        rw [← hYq, ← hYu, ← Real.rpow_add_one hYpos.ne', sub_add_cancel]
      have hupos : 0 < u := hYu ▸ Real.rpow_pos_of_pos hYpos _
      have hYA : Y ≤ 3 * D * A := by
        refine le_of_mul_le_mul_left ?_ hupos
        rw [← hsplit]
        exact h.trans_eq (by ring)
      have := Real.rpow_le_rpow hY hYA hq0.le
      rw [hYq, Real.mul_rpow h3 hA] at this
      linarith only [this, h₁, h₃]
    · have hsplit : U = v * Y ^ 2 := by
        rw [← hYq, ← hYv, ← Real.rpow_two, ← Real.rpow_add hYpos, sub_add_cancel]
      have hvpos : 0 < v := hYv ▸ Real.rpow_pos_of_pos hYpos _
      have hYG : Y ^ 2 ≤ 3 * D * G := by
        refine le_of_mul_le_mul_left ?_ hvpos
        rw [← hsplit]
        exact h.trans_eq (by ring)
      have := Real.rpow_le_rpow (sq_nonneg Y) hYG (div_nonneg hq0.le zero_le_two)
      rw [← Real.rpow_two, ← Real.rpow_mul hY, mul_div_cancel₀ q two_ne_zero, hYq,
        Real.mul_rpow h3 hG] at this
      linarith only [this, h₁, h₂]
  refine (hMU N le_rfl).trans (hfin.trans ?_)
  have hx : 0 ≤ M 0 + B := add_nonneg (hM 0) hB
  have hy : 0 ≤ A ^ q := Real.rpow_nonneg hA _
  have hz : 0 ≤ G ^ (q / 2) := Real.rpow_nonneg hG _
  have hcq : 0 ≤ (3 * D) ^ q := Real.rpow_nonneg h3 _
  have hcq2 : 0 ≤ (3 * D) ^ (q / 2) := Real.rpow_nonneg h3 _
  set C := 3 * D + (3 * D) ^ q + (3 * D) ^ (q / 2) with hC
  have e₁ : 3 * D ≤ C := by linarith only [hC, hcq, hcq2]
  have e₂ : (3 * D) ^ q ≤ C := by linarith only [hC, h3, hcq2]
  have e₃ : (3 * D) ^ (q / 2) ≤ C := by linarith only [hC, h3, hcq]
  linear_combination mul_le_mul_of_nonneg_right e₁ hx + mul_le_mul_of_nonneg_right e₂ hy +
    mul_le_mul_of_nonneg_right e₃ hz

/-- **`L^q` Gronwall with conditional moments.** Let `Z (k+1) = Z k + Δ k` for `k < N`, with
`Z k` known at time `k`. Suppose the conditional drift, second moment and `q`-th moment of `Δ k`
satisfy the bounds below, with step lengths `δ k` of total length at most `T`. Then `Z N` is in
`L^q`, and its moment is controlled by that of `Z 0` and the forcing terms `α, β, γ`. The constant
depends only on `q`, `K` and `T`. -/
theorem integral_norm_rpow_condRecursion_le {q : ℝ} (hq : 2 ≤ q) (K T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (δ : ℕ → ℝ) (N : ℕ) (Z Δ : ℕ → Ω → F)
      (α β γ : ℕ → Ω → ℝ),
      (∀ k < N, 0 ≤ δ k) → ∑ k ∈ Finset.range N, δ k ≤ T →
      (∀ k < N, StronglyMeasurable[𝓕 k] (Z k)) → MemLp (Z 0) (ENNReal.ofReal q) P →
      (∀ k < N, MemLp (Δ k) (ENNReal.ofReal q) P) →
      (∀ k < N, ∀ ω, Z (k + 1) ω = Z k ω + Δ k ω) →
      (∀ k < N, ∀ ω, 0 ≤ α k ω) → (∀ k < N, ∀ ω, 0 ≤ β k ω) → (∀ k < N, ∀ ω, 0 ≤ γ k ω) →
      (∀ k < N, MemLp (α k) (ENNReal.ofReal q) P) → (∀ k < N, Integrable (β k) P) →
      (∀ k < N, MemLp (γ k) (ENNReal.ofReal (q / 2)) P) →
      (∀ k < N, P[fun ω => ⟪Z k ω, Δ k ω⟫ | 𝓕 k] ≤ᵐ[P]
        fun ω => K * δ k * ‖Z k ω‖ ^ 2 + ‖Z k ω‖ * α k ω) →
      (∀ k < N, P[fun ω => ‖Δ k ω‖ ^ 2 | 𝓕 k] ≤ᵐ[P]
        fun ω => K * δ k * ‖Z k ω‖ ^ 2 + γ k ω) →
      (∀ k < N, P[fun ω => ‖Δ k ω‖ ^ q | 𝓕 k] ≤ᵐ[P]
        fun ω => K * δ k ^ (q / 2) * ‖Z k ω‖ ^ q + β k ω) →
      MemLp (Z N) (ENNReal.ofReal q) P ∧
        ∫ ω, ‖Z N ω‖ ^ q ∂P ≤ C * ((∫ ω, ‖Z 0 ω‖ ^ q ∂P) +
          (∑ k ∈ Finset.range N, (∫ ω, α k ω ^ q ∂P) ^ (1 / q)) ^ q +
          (∑ k ∈ Finset.range N, (∫ ω, γ k ω ^ (q / 2) ∂P) ^ (2 / q)) ^ (q / 2) +
          ∑ k ∈ Finset.range N, ∫ ω, β k ω ∂P) := by
  have hq0 : 0 < q := by linarith
  set K' := max K 0
  set T' := max T 0
  have hK' : 0 ≤ K' := le_max_right _ _
  set c := (q + q * (q - 1) * 2 ^ (q - 2)) * (K' * (2 + T' ^ (q / 2 - 1)) + 1) with hc_def
  have hc : 0 ≤ c := by
    have h1 : 0 ≤ q - 1 := by linarith
    have h2 : 0 ≤ T' ^ (q / 2 - 1) := Real.rpow_nonneg (le_max_right _ _) _
    positivity
  set D := Real.exp (c * T') * (c + 1)
  have hD : 0 ≤ 3 * D := mul_nonneg (by norm_num) (mul_nonneg (Real.exp_nonneg _) (by linarith))
  refine ⟨3 * D + (3 * D) ^ q + (3 * D) ^ (q / 2),
    add_nonneg (add_nonneg hD (Real.rpow_nonneg hD _)) (Real.rpow_nonneg hD _), ?_⟩
  intro Ω _ P _ F _ _ _ 𝓕 δ N Z Δ α β γ hδ hδT hZm hZ0 hΔ hrec hα₀ hβ₀ hγ₀ hα hβ hγ h₁ h₂ h₃
  have hZ (n : ℕ) (hn : n ≤ N) : MemLp (Z n) (ENNReal.ofReal q) P := by
    induction n with
    | zero => exact hZ0
    | succ n ih =>
      rw [show Z (n + 1) = Z n + Δ n from funext (hrec n hn)]
      exact (ih (Nat.le_of_succ_le hn)).add (hΔ n hn)
  refine ⟨hZ N le_rfl, ?_⟩
  refine condRecursion_gronwall (M := fun k => ∫ ω, ‖Z k ω‖ ^ q ∂P) hq hc N hδ
    (hδT.trans (le_max_left _ _))
    (fun k => integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _)
    (fun k hk => Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (hα₀ k hk ω) _) _)
    (fun k hk => Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (hγ₀ k hk ω) _) _)
    (fun k hk => integral_nonneg (hβ₀ k hk)) fun k hk => ?_
  have hδk : δ k ≤ T' := ((single_le_sum (fun i hi => hδ i (mem_range.mp hi))
    (mem_range.mpr hk)).trans hδT).trans (le_max_left _ _)
  have hKle : K ≤ K' := le_max_left _ _
  have hstep := condRecursion_step (P := P) hq hK' (hδ k hk) hδk (𝓕.le k) (hZm k hk)
    (hZ k hk.le) (hΔ k hk) (hα₀ k hk) (hβ₀ k hk) (hγ₀ k hk) (hα k hk) (hγ k hk) (hβ k hk)
    ((h₁ k hk).trans (ae_of_all _ fun ω => by
      have := hδ k hk
      dsimp only
      gcongr))
    ((h₂ k hk).trans (ae_of_all _ fun ω => by
      have := hδ k hk
      dsimp only
      gcongr))
    ((h₃ k hk).trans (ae_of_all _ fun ω => by
      have := Real.rpow_nonneg (hδ k hk) (q / 2)
      have := Real.rpow_nonneg (norm_nonneg (Z k ω)) q
      dsimp only
      gcongr))
  simp only [hrec k hk]
  exact hstep

end MatrixChaos
