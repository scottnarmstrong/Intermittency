module

public import MatrixChaos.Lengths.GramSde.Eq2.Cells
public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Common.Euler.L2.Energy
import MatrixChaos.Lengths.GramSde.Unique.Sum
import MatrixChaos.Lengths.GramSde.Stilde.Close
import MatrixChaos.Lengths.GramSde.Eq.Orth
import MatrixChaos.Lengths.GramSde.Eq.Step
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.L2.Block

/-! # The cell sums of `∫ Oᵗ dS O` are square integrable; freezing `O` on a coarse cell

`sections/06-pf-brownian.tex:47`. Let `S` be a Brownian driver adapted to `𝓕` with increments independent of
the past, `O` orthogonal and adapted, `A` adapted with `|A| ≤ K`. Replacing, in the coarse sum
`∑_j b A_j (∑_{i<M} O_iᵗ ΔS_i O_i) A_j`, the weights `O_i` of the fine steps by the value `O_j` at the left
end of the cell changes the energy by at most `4 b² K⁴ d · vr · t · ε`, where `ε` bounds `E|O_u - O_v|²` for
`|u - v| ≤ t/N`: the difference is a sum of two predictable sandwiches `X ΔS Y` (the isometry
`gramSum_energy_le`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open MatrixChaos.EulerL2
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {C₀ : ℝ} {S O A : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

private theorem gram2_weight_bound (b K : ℝ) (a p q : Matrix (Fin d) (Fin d) ℝ) (hK : 0 ≤ K)
    (ha : frobNorm a ≤ K) {Pp Qq : ℝ} (hp : frobNorm p ≤ Pp) (hq : frobNorm q ≤ Qq) :
    frobNorm (b • (a * p)) ^ 2 * frobNorm (q * a) ^ 2 ≤ b ^ 2 * K ^ 4 * Pp ^ 2 * Qq ^ 2 := by
  have h1 : frobNorm (b • (a * p)) ≤ |b| * (K * Pp) := by
    rw [frobNorm_smul_eq]
    exact mul_le_mul_of_nonneg_left ((frobNorm_mul_le a p).trans
      (mul_le_mul ha hp (frobNorm_nonneg _) hK)) (abs_nonneg _)
  have h2 : frobNorm (q * a) ≤ Qq * K :=
    (frobNorm_mul_le q a).trans (mul_le_mul hq ha (frobNorm_nonneg _)
      ((frobNorm_nonneg _).trans hq))
  calc _ ≤ (|b| * (K * Pp)) ^ 2 * (Qq * K) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ (frobNorm_nonneg _) h1 2)
          (pow_le_pow_left₀ (frobNorm_nonneg _) h2 2) (sq_nonneg _) (sq_nonneg _)
    _ = b ^ 2 * K ^ 4 * Pp ^ 2 * Qq ^ 2 := by rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring

variable (hB : ∀ Λ : ℝ≥0, IsEulerDriver P Λ C₀ S Sig) (hSa : ∀ t, Measurable[𝓕 t] (S t))
  (hind : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => S t ω - S s ω) inferInstance) (𝓕 s) P)
  (hOrth : ∀ t ω, (O t ω)ᵀ * O t ω = 1) (hOa : ∀ t, Measurable[𝓕 t] (O t))

include hB hSa hind hOrth hOa in
/-- The Riemann sums `∑ O_kᵗ ΔS_k O_k` of `S` are square integrable. -/
theorem gram2_memLp_sum {s t : ℝ≥0} (hst : s ≤ t) (N : ℕ) :
    ∀ i j, MemLp (fun ω => stochSum 0 S (fun u ω => (O u ω)ᵀ) O s t N ω i j) 2 P := by
  have hτN : gramUnif s t N N ≤ t := by
    rcases N.eq_zero_or_pos with rfl | hN
    · simpa [gramUnif] using hst
    · exact (gramUnif_last hst hN).le
  have key := gramSum_energy_le (hB t) (fun u _ => hSa u) (fun a b hab _ => hind a b hab)
    (gramUnif_mono (s := s) (t := t) N) N hτN (fun k ω => (O (gramUnif s t N k) ω)ᵀ)
    (fun k ω => O (gramUnif s t N k) ω) (fun _ _ => 1) (K := d) (Nat.cast_nonneg d)
    (fun k _ => gram_measurable_transpose (hOa _)) (fun k _ => hOa _) (fun _ _ => measurable_const)
    (fun _ _ i j => memLp_const ((1 : Matrix (Fin d) (Fin d) ℝ) i j))
    (fun k _ ω => by
      rw [gram_frobNorm_transpose, frobNorm_sq_of_orth (hOrth _ _), frobNorm_one_eq,
        Real.sq_sqrt (Nat.cast_nonneg d)])
  intro i j
  have e : (fun ω => stochSum 0 S (fun u ω => (O u ω)ᵀ) O s t N ω i j) =
      fun ω => (∑ k ∈ range N, (O (gramUnif s t N k) ω)ᵀ *
        (S (gramUnif s t N (k + 1)) ω - S (gramUnif s t N k) ω) * O (gramUnif s t N k) ω) i j :=
    funext fun ω => by rw [gramSum_eq_stochSum]; rfl
  rw [e]
  exact key.1 i j

include hB hSa hind hOrth hOa in
/-- **Freezing `O` on the coarse cells.** -/
theorem gram2_close {K b ε : ℝ} (hK : 0 ≤ K) (hAb : ∀ u ω, frobNorm (A u ω) ≤ K)
    (hAa : ∀ u, Measurable[𝓕 u] (A u)) (t : ℝ≥0) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hmod : ∀ u ≤ t, ∀ v ≤ t, |(u : ℝ) - v| ≤ t / N → energy P (fun ω => O u ω - O v ω) ≤ ε) :
    (∀ i j, MemLp (fun ω => (∑ j ∈ range N, (b • A (gramUnif 0 t N j) ω) *
        stochSum 0 S (fun u ω => (O u ω)ᵀ) O (gramUnif 0 t N j) (gramUnif 0 t N (j + 1)) M ω *
          A (gramUnif 0 t N j) ω -
      stochSum 0 S (fun u ω => b • (A u ω * (O u ω)ᵀ)) (fun u ω => O u ω * A u ω) 0 t N ω) i j)
      2 P) ∧
    energy P (fun ω => ∑ j ∈ range N, (b • A (gramUnif 0 t N j) ω) *
        stochSum 0 S (fun u ω => (O u ω)ᵀ) O (gramUnif 0 t N j) (gramUnif 0 t N (j + 1)) M ω *
          A (gramUnif 0 t N j) ω -
      stochSum 0 S (fun u ω => b • (A u ω * (O u ω)ᵀ)) (fun u ω => O u ω * A u ω) 0 t N ω) ≤
      4 * (b ^ 2 * K ^ 4 * d * (varianceRate d C₀ * t) * ε) := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hNM : 0 < N * M := Nat.mul_pos hN hM
  have hOm (u : ℝ≥0) : Measurable (O u) := (hOa u).mono (𝓕.le u) le_rfl
  set τ : ℕ → ℝ≥0 := gramUnif 0 t (N * M) with hτ
  have hτm : Monotone τ := gramUnif_mono (N * M)
  have hτN : τ (N * M) = t := gramUnif_last zero_le hNM
  have hτt (k : ℕ) (hk : k ≤ N * M) : τ k ≤ t := hτN ▸ hτm hk
  have hc0 (j : ℕ) : gramUnif 0 t N j = τ (j * M) := by
    have := gram2_unif_cell (t := t) hN hM j 0
    rwa [gramUnif_zero] at this
  have hcle (k : ℕ) : gramUnif 0 t N (k / M) ≤ τ k := by
    rw [hc0]; exact hτm (Nat.div_mul_le_self k M)
  have hdist (k : ℕ) : ((τ k : ℝ≥0) : ℝ) - gramUnif 0 t N (k / M) ≤ t / N := by
    have h1 : τ k ≤ gramUnif 0 t N (k / M + 1) := by
      rw [hc0]; exact hτm (by rw [mul_comm]; exact (Nat.lt_mul_div_succ k hM).le)
    have h2 := gramUnif_step (s := 0) (zero_le : (0 : ℝ≥0) ≤ t) N (k / M)
    have h3 : ((τ k : ℝ≥0) : ℝ) ≤ gramUnif 0 t N (k / M + 1) := NNReal.coe_le_coe.2 h1
    simp only [NNReal.coe_zero, sub_zero] at h2
    linarith
  set c : ℕ → ℝ≥0 := fun k => gramUnif 0 t N (k / M) with hc
  have hct (k : ℕ) (hk : k ≤ N * M) : c k ≤ t := (hcle k).trans (hτt k hk)
  have hmodk (k : ℕ) (hk : k ≤ N * M) : energy P (fun ω => O (τ k) ω - O (c k) ω) ≤ ε := by
    refine hmod _ (hτt k hk) _ (hct k hk) ?_
    have h0 : ((c k : ℝ≥0) : ℝ) ≤ τ k := NNReal.coe_le_coe.2 (hcle k)
    rw [abs_le]
    constructor
    · have : (0 : ℝ) ≤ t / N := by positivity
      linarith
    · exact hdist k
  -- the weights
  set Z : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun k ω => O (τ k) ω - O (c k) ω with hZ
  have hOb (u : ℝ≥0) (ω : Ω) : frobNorm (O u ω) ≤ Real.sqrt d := by
    rw [← Real.sqrt_sq (frobNorm_nonneg _), frobNorm_sq_of_orth (hOrth u ω)]
  have hZ₂ (k : ℕ) (i j : Fin d) : MemLp (fun ω => Z k ω i j) 2 P :=
    MemLp.of_bound ((((hOm (τ k)).sub (hOm (c k))).eval_matrix (i := i) (j := j)).aestronglyMeasurable)
      (2 * Real.sqrt d) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact (abs_apply_le_frobNorm _ i j).trans
          ((gram_frobNorm_sub_le _ _).trans (by linarith [hOb (τ k) ω, hOb (c k) ω])))
  have hZa (k : ℕ) : Measurable[𝓕 (τ k)] (Z k) :=
    (hOa _).sub ((hOa _).mono (𝓕.mono (hcle k)) le_rfl)
  have hAa' (k : ℕ) : Measurable[𝓕 (τ k)] (A (c k)) := (hAa _).mono (𝓕.mono (hcle k)) le_rfl
  have hOa' (k : ℕ) : Measurable[𝓕 (τ k)] (O (c k)) := (hOa _).mono (𝓕.mono (hcle k)) le_rfl
  have hK1 : 0 ≤ b ^ 2 * K ^ 4 * d := by positivity
  have hvr : 0 ≤ varianceRate d C₀ := varianceRate_nonneg
  have hstep (k : ℕ) : ((τ (k + 1) : ℝ≥0) : ℝ) - τ k = t / ((N * M : ℕ) : ℝ) := by
    rw [hτ, gramUnif_step zero_le]; simp
  have core (X Y : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (hXa : ∀ k < N * M, Measurable[𝓕 (τ k)] (X k))
      (hYa : ∀ k < N * M, Measurable[𝓕 (τ k)] (Y k))
      (hb : ∀ k < N * M, ∀ ω, frobNorm (X k ω) ^ 2 * frobNorm (Y k ω) ^ 2 ≤
        b ^ 2 * K ^ 4 * d * frobNorm (Z k ω) ^ 2) :
      (∀ i j, MemLp (fun ω => (∑ k ∈ range (N * M),
          X k ω * (S (τ (k + 1)) ω - S (τ k) ω) * Y k ω) i j) 2 P) ∧
      energy P (fun ω => ∑ k ∈ range (N * M), X k ω * (S (τ (k + 1)) ω - S (τ k) ω) * Y k ω) ≤
        b ^ 2 * K ^ 4 * d * (varianceRate d C₀ * t) * ε := by
    obtain ⟨h1, h2⟩ := gramSum_energy_le (hB t) (fun u _ => hSa u) (fun a b hab _ => hind a b hab)
      hτm (N * M) hτN.le X Y Z hK1 hXa hYa (fun k _ => hZa k) (fun k _ => hZ₂ k) hb
    refine ⟨h1, h2.trans ?_⟩
    calc _ ≤ ∑ k ∈ range (N * M), b ^ 2 * K ^ 4 * d * (varianceRate d C₀ * (t / ((N * M : ℕ) : ℝ))) * ε :=
          sum_le_sum fun k hk => by
            rw [hstep k]
            exact mul_le_mul_of_nonneg_left (hmodk k (mem_range.1 hk).le)
              (mul_nonneg hK1 (mul_nonneg hvr (by positivity)))
      _ = b ^ 2 * K ^ 4 * d * (varianceRate d C₀ * t) * ε := by
          have : ((N * M : ℕ) : ℝ) ≠ 0 := by positivity
          rw [sum_const, card_range, nsmul_eq_mul]
          field_simp
  have hAm (k : ℕ) : Measurable[𝓕 (τ k)] (A (c k)) := hAa' k
  obtain ⟨hX1, hX1e⟩ := core (fun k ω => b • (A (c k) ω * ((O (τ k) ω)ᵀ - (O (c k) ω)ᵀ)))
    (fun k ω => O (τ k) ω * A (c k) ω)
    (fun k _ => ((gram_measurable_mul (hAm k) ((gram_measurable_transpose (hOa _)).sub
      (gram_measurable_transpose (hOa' k)))).const_smul b))
    (fun k _ => gram_measurable_mul (hOa _) (hAm k))
    (fun k _ ω => by
      refine (gram2_weight_bound b K (A (c k) ω) ((O (τ k) ω)ᵀ - (O (c k) ω)ᵀ) (O (τ k) ω) hK
        (hAb _ ω) (Pp := frobNorm (Z k ω)) (Qq := Real.sqrt d) ?_ (hOb _ ω)).trans_eq ?_
      · rw [← transpose_sub, gram_frobNorm_transpose]
      · rw [Real.sq_sqrt (Nat.cast_nonneg d)]; ring)
  obtain ⟨hX2, hX2e⟩ := core (fun k ω => b • (A (c k) ω * (O (c k) ω)ᵀ))
    (fun k ω => (O (τ k) ω - O (c k) ω) * A (c k) ω)
    (fun k _ => ((gram_measurable_mul (hAm k) (gram_measurable_transpose (hOa' k))).const_smul b))
    (fun k _ => gram_measurable_mul (hZa k) (hAm k))
    (fun k _ ω => by
      refine (gram2_weight_bound b K (A (c k) ω) ((O (c k) ω)ᵀ) (O (τ k) ω - O (c k) ω) hK
        (hAb _ ω) (Pp := Real.sqrt d) (Qq := frobNorm (Z k ω)) ?_ le_rfl).trans_eq ?_
      · rw [gram_frobNorm_transpose]; exact hOb _ ω
      · rw [Real.sq_sqrt (Nat.cast_nonneg d)])
  have hfin := gram_close_final hX1 hX2 hX1e hX2e (f := fun ω => ∑ j ∈ range N,
      (b • A (gramUnif 0 t N j) ω) *
        stochSum 0 S (fun u ω => (O u ω)ᵀ) O (gramUnif 0 t N j) (gramUnif 0 t N (j + 1)) M ω *
          A (gramUnif 0 t N j) ω -
      stochSum 0 S (fun u ω => b • (A u ω * (O u ω)ᵀ)) (fun u ω => O u ω * A u ω) 0 t N ω)
    (fun ω => by
      rw [gram2_cells_eq b t hN hM ω, gram2_coarse_eq b t hN hM ω, ← sum_sub_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, mul_assoc, smul_sub, hc]
      abel)
  exact hfin

end MatrixChaos
