module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Lengths.GramSde.Unique.Step
public import MatrixChaos.Common.Euler.L2.Block

/-! # The isometry for two-sided predictable sums

For a Brownian driver `B`, `m`-predictable `X_k, Y_k` and `Z_k` with `|X_k|²|Y_k|² ≤ K|Z_k|²`,
the sum `∑_k X_k ΔB_k Y_k` is square integrable with
`E|∑|² ≤ K ∑_k (variance rate) Δτ_k E|Z_k|²` (the two-sided version of `itoSum_mul_energy_le`,
proved by induction with the update lemma `gramStep_energy_le`).
-/

public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal ENNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {Λ : ℝ≥0} {C₀ : ℝ}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

open EulerL2 in
/-- **Isometry for `∑ X_k ΔB_k Y_k`.** -/
theorem gramSum_energy_le (hB : IsEulerDriver P Λ C₀ B Sig)
    (hBa : ∀ t ≤ Λ, Measurable[𝓕 t] (B t))
    (hind : ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (N : ℕ) (hN : τ N ≤ Λ)
    (X Y Z : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hXa : ∀ k < N, Measurable[𝓕 (τ k)] (X k)) (hYa : ∀ k < N, Measurable[𝓕 (τ k)] (Y k))
    (hZa : ∀ k < N, Measurable[𝓕 (τ k)] (Z k))
    (hZ₂ : ∀ k < N, ∀ i j, MemLp (fun ω => Z k ω i j) 2 P)
    (hb : ∀ k < N, ∀ ω, frobNorm (X k ω) ^ 2 * frobNorm (Y k ω) ^ 2 ≤ K * frobNorm (Z k ω) ^ 2) :
    (∀ i j, MemLp (fun ω => (∑ k ∈ range N,
        X k ω * (B (τ (k + 1)) ω - B (τ k) ω) * Y k ω) i j) 2 P) ∧
    energy P (fun ω => ∑ k ∈ range N, X k ω * (B (τ (k + 1)) ω - B (τ k) ω) * Y k ω) ≤
      ∑ k ∈ range N, K * (varianceRate d C₀ * ((τ (k + 1) : ℝ) - τ k)) * energy P (Z k) := by
  have := hB.isProbabilityMeasure
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  let U (k : ℕ) (ω : Ω) := B (τ (k + 1)) ω - B (τ k) ω
  let S (n : ℕ) (ω : Ω) := ∑ k ∈ range n, X k ω * U k ω * Y k ω
  change (∀ i j, MemLp (fun ω => S N ω i j) 2 P) ∧ energy P (S N) ≤ _
  have htime {k : ℕ} (hk : k ≤ N) : τ k ≤ Λ := (hτ hk).trans hN
  have hUm (k : ℕ) (hk : k < N) : Measurable (U k) :=
    (hB.measurable _).sub (hB.measurable _)
  have hSm {n : ℕ} (hn : n ≤ N) : Measurable[𝓕 (τ n)] (S n) := by
    refine Finset.measurable_sum _ fun k hk => ?_
    have hkn := mem_range.mp hk
    have hks : k + 1 ≤ n := hkn
    have hl := (hBa _ (htime (hks.trans hn))).mono (𝓕.mono (hτ hks)) le_rfl
    have hr := (hBa _ (htime (hkn.le.trans hn))).mono (𝓕.mono (hτ hkn.le)) le_rfl
    exact gramMeasurable_mul (gramMeasurable_mul
      ((hXa _ (hkn.trans_le hn)).mono (𝓕.mono (hτ hkn.le)) le_rfl) (euler_measurable_sub hl hr))
      ((hYa _ (hkn.trans_le hn)).mono (𝓕.mono (hτ hkn.le)) le_rfl)
  have hstep (n : ℕ) : S (n + 1) = fun ω => S n ω + X n ω * U n ω * Y n ω :=
    funext fun ω => sum_range_succ _ _
  have hvar {n : ℕ} (hn : n < N) : energy P (U n) ≤
      varianceRate d C₀ * ((τ (n + 1) : ℝ) - τ n) :=
    energy_increment_le hB (hτ n.le_succ) (htime hn)
  suffices ∀ n ≤ N,
      (∀ i j, MemLp (fun ω => S n ω i j) 2 P) ∧ energy P (S n) ≤
        ∑ k ∈ range n, K * (varianceRate d C₀ * ((τ (k + 1) : ℝ) - τ k)) * energy P (Z k) from
    this N le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    have h0 : ∀ i j, MemLp (fun ω => S 0 ω i j) 2 P := fun i j => by
      simpa only [S, range_zero, sum_empty, Matrix.zero_apply] using
        (memLp_const (μ := P) (p := 2) (0 : ℝ))
    exact ⟨h0, by rw [energy_eq_sum h0]; simp [S]⟩
  | succ n ih =>
    intro hn
    obtain ⟨hS₂, hS⟩ := ih (n.le_succ.trans hn)
    have hnN : n < N := hn
    have hUn : ∀ i j, MemLp (fun ω => U n ω i j) 2 P :=
      fun i j => hB.memLp_increment (htime (n.le_succ.trans hn)) (htime hn) i j ENNReal.ofNat_ne_top
    have hmean : ∀ i j, ∫ ω, U n ω i j ∂P = 0 :=
      hB.integral_increment (htime (n.le_succ.trans hn)) (htime hn)
    obtain ⟨h1, h2⟩ := gramStep_energy_le 𝓕 (τ n) (hUm n hnN)
      (hind _ _ (hτ n.le_succ) (htime hn)) (hSm (n.le_succ.trans hn)) (hXa n hnN) (hYa n hnN)
      (hZa n hnN) hUn hmean hS₂ (hZ₂ n hnN) (hb n hnN)
    rw [hstep]
    refine ⟨h1, h2.trans ?_⟩
    rw [sum_range_succ]
    exact add_le_add hS (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hvar hnN) hK) (energy_nonneg _))

end MatrixChaos
