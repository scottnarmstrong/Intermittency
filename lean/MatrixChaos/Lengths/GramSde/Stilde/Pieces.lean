module

public import MatrixChaos.Lengths.GramSde.Unique.Sum

/-! # The isometry for two-sided sums over pieces with gaps

`gramSum_energy_le` is stated for consecutive pieces `[τ_k, τ_{k+1}]`.  Here the pieces
`[lo_i, hi_i]` are ordered (`hi_i ≤ lo_{i+1}`) but may leave gaps; the sum
`∑ X_i (B_{hi_i} - B_{lo_i}) Y_i` has the same bound (interleave empty pieces with weight `0`).
-/

public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal ENNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {Λ : ℝ≥0} {C₀ : ℝ}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

private theorem gramPieces_sum_interleave {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ → A) :
    ∑ m ∈ range (2 * N), (if m % 2 = 0 then f (m / 2) else 0) = ∑ i ∈ range N, f i := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    have h1 : (2 * n) % 2 = 0 := by omega
    have h2 : (2 * n + 1) % 2 ≠ 0 := by omega
    have h3 : (2 * n) / 2 = n := by omega
    simp [h1, h3]

open EulerL2 in
/-- **Isometry over pieces with gaps**: for ordered pieces `[lo_i, hi_i] ⊂ [0, Λ]`, predictable
weights `X_i, Y_i` (measurable at `lo_i`) with `|X_i|²|Y_i|² ≤ K |Z_i|²`. -/
theorem gramPieces_energy_le (hB : IsEulerDriver P Λ C₀ B Sig)
    (hBa : ∀ t ≤ Λ, Measurable[𝓕 t] (B t))
    (hind : ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
    {lo hi : ℕ → ℝ≥0} (hlh : ∀ i, lo i ≤ hi i) (hgap : ∀ i, hi i ≤ lo (i + 1)) (N : ℕ)
    (hN : lo N ≤ Λ)
    (X Y Z : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hXa : ∀ k < N, Measurable[𝓕 (lo k)] (X k)) (hYa : ∀ k < N, Measurable[𝓕 (lo k)] (Y k))
    (hZa : ∀ k < N, Measurable[𝓕 (lo k)] (Z k))
    (hZ₂ : ∀ k < N, ∀ i j, MemLp (fun ω => Z k ω i j) 2 P)
    (hb : ∀ k < N, ∀ ω, frobNorm (X k ω) ^ 2 * frobNorm (Y k ω) ^ 2 ≤ K * frobNorm (Z k ω) ^ 2) :
    (∀ i j, MemLp (fun ω => (∑ k ∈ range N,
        X k ω * (B (hi k) ω - B (lo k) ω) * Y k ω) i j) 2 P) ∧
    energy P (fun ω => ∑ k ∈ range N, X k ω * (B (hi k) ω - B (lo k) ω) * Y k ω) ≤
      ∑ k ∈ range N, K * (varianceRate d C₀ * ((hi k : ℝ) - lo k)) * energy P (Z k) := by
  have := hB.isProbabilityMeasure
  let τ (m : ℕ) : ℝ≥0 := if m % 2 = 0 then lo (m / 2) else hi (m / 2)
  have hτs (m : ℕ) : τ m ≤ τ (m + 1) := by
    rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
    · have h1 : (2 * i) % 2 = 0 := by omega
      have h2 : (2 * i + 1) % 2 ≠ 0 := by omega
      simp only [τ, h1, h2, ite_true, ite_false, show 2 * i / 2 = i by omega,
        show (2 * i + 1) / 2 = i by omega]
      exact hlh i
    · have h1 : (2 * i + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * i + 1 + 1) % 2 = 0 := by omega
      simp only [τ, h1, h2, ite_true, ite_false, show (2 * i + 1) / 2 = i by omega,
        show (2 * i + 1 + 1) / 2 = i + 1 by omega]
      exact hgap i
  have hτ : Monotone τ := monotone_nat_of_le_succ hτs
  have hev (i : ℕ) : (2 * i) % 2 = 0 := by omega
  have hev' (i : ℕ) : (2 * i) / 2 = i := by omega
  have hod (i : ℕ) : (2 * i + 1) % 2 ≠ 0 := by omega
  have hod' (i : ℕ) : (2 * i + 1) / 2 = i := by omega
  have hτe (i : ℕ) : τ (2 * i) = lo i := by simp [τ, hev, hev']
  have hτo (i : ℕ) : τ (2 * i + 1) = hi i := by simp [τ, hod']
  have hτN : τ (2 * N) ≤ Λ := by rw [hτe]; exact hN
  let W (A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
    if m % 2 = 0 then A (m / 2) ω else 0
  have hWa {A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k < N, Measurable[𝓕 (lo k)] (A k))
      (m : ℕ) (hm : m < 2 * N) : Measurable[𝓕 (τ m)] (W A m) := by
    by_cases h : m % 2 = 0
    · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i := ⟨m / 2, by omega⟩
      have := hA i (by omega)
      rw [hτe]
      simpa [W, hev, hev'] using this
    · simp only [W, h, ite_false]
      exact measurable_const
  have key := gramSum_energy_le hB hBa hind hτ (2 * N) hτN (W X) (W Y) (W Z) hK
    (fun m hm => hWa hXa m hm) (fun m hm => hWa hYa m hm) (fun m hm => hWa hZa m hm)
    (fun m hm i j => by
      by_cases h : m % 2 = 0
      · simpa only [W, h, ite_true] using hZ₂ (m / 2) (by omega) i j
      · simpa only [W, h, ite_false, Matrix.zero_apply] using memLp_const (μ := P) (p := 2) (0 : ℝ))
    (fun m hm ω => by
      by_cases h : m % 2 = 0
      · simpa only [W, h, ite_true] using hb (m / 2) (by omega) ω
      · simp [W, h, frobNorm, frob])
  have hsum (ω : Ω) : ∑ m ∈ range (2 * N), W X m ω * (B (τ (m + 1)) ω - B (τ m) ω) * W Y m ω =
      ∑ k ∈ range N, X k ω * (B (hi k) ω - B (lo k) ω) * Y k ω := by
    rw [← gramPieces_sum_interleave N (fun k => X k ω * (B (hi k) ω - B (lo k) ω) * Y k ω)]
    refine sum_congr rfl fun m _ => ?_
    by_cases h : m % 2 = 0
    · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i := ⟨m / 2, by omega⟩
      simp [W, hev, hev', hτe, hτo]
    · simp [W, h]
  simp only [hsum] at key
  refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
  rw [← gramPieces_sum_interleave N (fun k => K * (varianceRate d C₀ * ((hi k : ℝ) - lo k)) * energy P (Z k))]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : m % 2 = 0
  · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i := ⟨m / 2, by omega⟩
    simp [W, hev, hev', hτe, hτo]
  · have : energy P (W Z m) = 0 := by simp [W, h, energy, frobNorm, frob]
    simp [h, this]

end MatrixChaos
