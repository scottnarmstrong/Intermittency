module

public import MatrixChaos.Lengths.GramSde.Eq2.Close
public import MatrixChaos.Frozen.Defs.TendstoInL2
import MatrixChaos.Lengths.GramSde.Eq2.Mul
import MatrixChaos.Lengths.GramSde.Eq.Orth
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Lengths.GramSde.Stilde.Modulus
import MatrixChaos.Lengths.GramSde.Stilde.Limit
import MatrixChaos.Lengths.GramSde.StildeLaw.Sums

/-! # Associativity of the Riemann sums

`sections/06-pf-brownian.tex:47`. If `T_t - T_s` is the `L²` limit of the sums `∑ O_kᵗ ΔS_k O_k` over the
uniform partitions of `[s, t]`, then for adapted `A` with `|A| ≤ K`
`∑_j b A_j (T_{j+1} - T_j) A_j - ∑_j b A_j O_jᵗ ΔS_j O_j A_j → 0` in `L²` over the dyadic partitions of
`[0, t]`: refine each cell (`gram2_close` freezes `O` on the cells, uniformly in the refinement) and let the
refinement tend to infinity (`L²` convergence of the cell sums, bounded multipliers).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open MatrixChaos.EulerL2
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {C₀ : ℝ} {S O A T : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

variable (hB : ∀ Λ : ℝ≥0, IsEulerDriver P Λ C₀ S Sig) (hSa : ∀ t, Measurable[𝓕 t] (S t))
  (hind : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => S t ω - S s ω) inferInstance) (𝓕 s) P)
  (hOrth : ∀ t ω, (O t ω)ᵀ * O t ω = 1) (hOa : ∀ t, Measurable[𝓕 t] (O t))
  (hOc : ∀ᵐ ω ∂P, Continuous fun t => O t ω) (hTm : ∀ t, Measurable (T t))
  (hT : ∀ s t : ℝ≥0, s ≤ t →
    TendstoInL2 P (fun n : ℕ => fun ω => stochSum 0 S (fun u ω => (O u ω)ᵀ) O s t (2 ^ n) ω)
      atTop (fun ω => T t ω - T s ω))

include hB hSa hind hOrth hOa hT in
/-- For a fixed number `N` of coarse cells, the refined sums converge in `L²` to the sum of the
increments of `T`. -/
theorem gram2_cells_tendsto {K b : ℝ} (hK : 0 ≤ K) (hAb : ∀ u ω, frobNorm (A u ω) ≤ K)
    (hAa : ∀ u, Measurable[𝓕 u] (A u)) (hTm : ∀ t, Measurable (T t)) (t : ℝ≥0) {N : ℕ} {B : ℝ}
    (hB0 : 0 < B) :
    ∀ᶠ m : ℕ in atTop,
      (∀ i j, MemLp (fun ω => (∑ j ∈ range N, (b • A (gramUnif 0 t N j) ω) *
          stochSum 0 S (fun u ω => (O u ω)ᵀ) O (gramUnif 0 t N j) (gramUnif 0 t N (j + 1))
            (2 ^ m) ω * A (gramUnif 0 t N j) ω -
        ∑ j ∈ range N, (b • A (gramUnif 0 t N j) ω) *
          (T (gramUnif 0 t N (j + 1)) ω - T (gramUnif 0 t N j) ω) * A (gramUnif 0 t N j) ω) i j)
        2 P) ∧
      energy P (fun ω => ∑ j ∈ range N, (b • A (gramUnif 0 t N j) ω) *
          stochSum 0 S (fun u ω => (O u ω)ᵀ) O (gramUnif 0 t N j) (gramUnif 0 t N (j + 1))
            (2 ^ m) ω * A (gramUnif 0 t N j) ω -
        ∑ j ∈ range N, (b • A (gramUnif 0 t N j) ω) *
          (T (gramUnif 0 t N (j + 1)) ω - T (gramUnif 0 t N j) ω) * A (gramUnif 0 t N j) ω) ≤
        B := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hAm (u : ℝ≥0) : Measurable (A u) := (hAa u).mono (𝓕.le u) le_rfl
  have hcell (s u : ℝ≥0) (m : ℕ) :
      Measurable fun ω => stochSum 0 S (fun u ω => (O u ω)ᵀ) O s u m ω := by
    have e : (fun ω => stochSum 0 S (fun u ω => (O u ω)ᵀ) O s u m ω) = gramSum S O (gramUnif s u m) m :=
      funext fun ω => gramSum_eq_stochSum S O s u m ω
    rw [e]
    exact (gram_measurable_gramSum hSa hOa (gramUnif_mono (s := s) (t := u) m) m).mono
      (𝓕.le _) le_rfl
  set c : ℕ → ℝ≥0 := gramUnif 0 t N with hc
  have hcm (j : ℕ) : c j ≤ c (j + 1) := gramUnif_mono N (Nat.le_succ j)
  set q : ℝ := (2 : ℝ) ^ N * N * ((|b| * K) ^ 2 * K ^ 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hε : 0 < B / (q + 1) := by positivity
  have hj (j : ℕ) (_ : j ∈ range N) : ∀ᶠ m : ℕ in atTop, energy P (fun ω =>
      stochSum 0 S (fun u ω => (O u ω)ᵀ) O (c j) (c (j + 1)) (2 ^ m) ω -
        (T (c (j + 1)) ω - T (c j) ω)) ≤ B / (q + 1) :=
    gram_energy_of_tendstoInL2 (fun m => gram2_memLp_sum hB hSa hind hOrth hOa (hcm j) (2 ^ m))
      (hT _ _ (hcm j)) _ hε
  filter_upwards [(eventually_all_finset (range N)).2 hj] with m hm
  have hD (j : ℕ) (hj : j ∈ range N) : (∀ a e, MemLp (fun ω => ((b • A (c j) ω) *
      (stochSum 0 S (fun u ω => (O u ω)ᵀ) O (c j) (c (j + 1)) (2 ^ m) ω -
        (T (c (j + 1)) ω - T (c j) ω)) * A (c j) ω) a e) 2 P) ∧
      energy P (fun ω => (b • A (c j) ω) *
      (stochSum 0 S (fun u ω => (O u ω)ᵀ) O (c j) (c (j + 1)) (2 ^ m) ω -
        (T (c (j + 1)) ω - T (c j) ω)) * A (c j) ω) ≤ (|b| * K) ^ 2 * K ^ 2 * (B / (q + 1)) := by
    have hmem : ∀ a e, MemLp (fun ω => (stochSum 0 S (fun u ω => (O u ω)ᵀ) O (c j) (c (j + 1))
        (2 ^ m) ω - (T (c (j + 1)) ω - T (c j) ω)) a e) 2 P := fun a e =>
      (gram2_memLp_sum hB hSa hind hOrth hOa (hcm j) (2 ^ m) a e).sub ((hT _ _ (hcm j)).1 a e)
    obtain ⟨h1, h2⟩ := gram2_energy_mul_le (P := P) (A := fun ω => b • A (c j) ω)
      (B := fun ω => A (c j) ω) (M := fun ω => stochSum 0 S (fun u ω => (O u ω)ᵀ) O (c j)
        (c (j + 1)) (2 ^ m) ω - (T (c (j + 1)) ω - T (c j) ω)) (KA := |b| * K) (KB := K)
      (by positivity) ((hAm _).const_smul b) (hAm _)
      ((hcell _ _ _).sub ((hTm _).sub (hTm _)))
      (fun ω => by rw [frobNorm_smul_eq]; exact mul_le_mul_of_nonneg_left (hAb _ ω) (abs_nonneg _))
      (fun ω => hAb _ ω) hmem
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (hm j hj) (by positivity))⟩
  obtain ⟨h1, h2⟩ := gram2_energy_sum_le (P := P) N (fun j hj => (hD j (mem_range.2 hj)).1)
  have e (ω : Ω) : ∑ j ∈ range N, (b • A (c j) ω) *
        stochSum 0 S (fun u ω => (O u ω)ᵀ) O (c j) (c (j + 1)) (2 ^ m) ω * A (c j) ω -
      ∑ j ∈ range N, (b • A (c j) ω) * (T (c (j + 1)) ω - T (c j) ω) * A (c j) ω =
      ∑ j ∈ range N, (b • A (c j) ω) *
        (stochSum 0 S (fun u ω => (O u ω)ᵀ) O (c j) (c (j + 1)) (2 ^ m) ω -
          (T (c (j + 1)) ω - T (c j) ω)) * A (c j) ω := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by simp only [mul_sub, sub_mul]
  simp only [e]
  refine ⟨h1, h2.trans ?_⟩
  calc _ ≤ 2 ^ N * ∑ j ∈ range N, (|b| * K) ^ 2 * K ^ 2 * (B / (q + 1)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => (hD j hj).2) (by positivity)
    _ = q * (B / (q + 1)) := by rw [sum_const, card_range, nsmul_eq_mul, hq]; ring
    _ ≤ B := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith

include hB hSa hind hOrth hOa hOc hTm hT in
/-- **Associativity of the Riemann sums.** -/
theorem gram2_assoc {K b : ℝ} (hK : 0 ≤ K) (hAb : ∀ u ω, frobNorm (A u ω) ≤ K)
    (hAa : ∀ u, Measurable[𝓕 u] (A u)) (t : ℝ≥0) :
    TendstoInL2 P (fun n : ℕ => fun ω =>
      stochSum 0 T (fun u ω => b • A u ω) A 0 t (2 ^ n) ω -
        stochSum 0 S (fun u ω => b • (A u ω * (O u ω)ᵀ)) (fun u ω => O u ω * A u ω) 0 t (2 ^ n) ω)
      atTop (fun _ => 0) := by
  have hOm (u : ℝ≥0) : Measurable (O u) := (hOa u).mono (𝓕.le u) le_rfl
  have key : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ i j, MemLp (fun ω => (stochSum 0 T (fun u ω => b • A u ω) A 0 t (2 ^ n) ω -
        stochSum 0 S (fun u ω => b • (A u ω * (O u ω)ᵀ)) (fun u ω => O u ω * A u ω) 0 t (2 ^ n) ω)
          i j) 2 P) ∧
      energy P (fun ω => stochSum 0 T (fun u ω => b • A u ω) A 0 t (2 ^ n) ω -
        stochSum 0 S (fun u ω => b • (A u ω * (O u ω)ᵀ)) (fun u ω => O u ω * A u ω) 0 t (2 ^ n) ω)
        ≤ ε := by
    intro ε hε
    set Q : ℝ := b ^ 2 * K ^ 4 * d * (varianceRate d C₀ * t) with hQ
    have hQ0 : 0 ≤ Q := mul_nonneg (by positivity) (mul_nonneg varianceRate_nonneg t.2)
    set η : ℝ := ε / (16 * Q + 4) with hηdef
    have hη : 0 < η := by positivity
    obtain ⟨δ, hδ, hmod⟩ := gram_modulus hOm (gram_frobNorm_orth_le hOrth) hOc t hη
    have hev : ∀ᶠ n : ℕ in atTop, (t : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ δ := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (t : ℝ)
      rw [mul_zero] at h
      filter_upwards [h.eventually (gt_mem_nhds hδ)] with n hn
      convert hn.le using 1
      push_cast
      rw [one_div, inv_pow, div_eq_mul_inv]
    filter_upwards [hev] with n hn
    have hN : 0 < 2 ^ n := by positivity
    have hX (ω : Ω) := gram2_stochSum_eq (A := A) (T := T) b t (2 ^ n) ω
    simp only [hX]
    obtain ⟨m, hm1, hm2⟩ := (gram2_cells_tendsto hB hSa hind hOrth hOa hT hK hAb hAa hTm t
      (N := 2 ^ n) (b := b) (B := 4 * (Q * η) + η) (by positivity)).exists
    obtain ⟨hc1, hc2⟩ := gram2_close hB hSa hind hOrth hOa hK hAb hAa t (b := b) hN
      (Nat.two_pow_pos m) (fun u hu v hv huv => hmod u hu v hv (huv.trans hn))
    have hfin := gram_close_final (f := fun ω => ∑ j ∈ range (2 ^ n),
        (b • A (gramUnif 0 t (2 ^ n) j) ω) *
          (T (gramUnif 0 t (2 ^ n) (j + 1)) ω - T (gramUnif 0 t (2 ^ n) j) ω) *
            A (gramUnif 0 t (2 ^ n) j) ω -
        stochSum 0 S (fun u ω => b • (A u ω * (O u ω)ᵀ)) (fun u ω => O u ω * A u ω) 0 t (2 ^ n) ω)
      (V₁ := fun ω => (-1 : ℝ) • (∑ j ∈ range (2 ^ n),
      (b • A (gramUnif 0 t (2 ^ n) j) ω) * stochSum 0 S (fun u ω => (O u ω)ᵀ) O
        (gramUnif 0 t (2 ^ n) j) (gramUnif 0 t (2 ^ n) (j + 1)) (2 ^ m) ω *
          A (gramUnif 0 t (2 ^ n) j) ω -
      ∑ j ∈ range (2 ^ n), (b • A (gramUnif 0 t (2 ^ n) j) ω) *
        (T (gramUnif 0 t (2 ^ n) (j + 1)) ω - T (gramUnif 0 t (2 ^ n) j) ω) *
          A (gramUnif 0 t (2 ^ n) j) ω))
      (V₂ := fun ω => ∑ j ∈ range (2 ^ n), (b • A (gramUnif 0 t (2 ^ n) j) ω) *
        stochSum 0 S (fun u ω => (O u ω)ᵀ) O (gramUnif 0 t (2 ^ n) j)
          (gramUnif 0 t (2 ^ n) (j + 1)) (2 ^ m) ω * A (gramUnif 0 t (2 ^ n) j) ω -
        stochSum 0 S (fun u ω => b • (A u ω * (O u ω)ᵀ)) (fun u ω => O u ω * A u ω) 0 t (2 ^ n) ω)
      (B := 4 * (Q * η) + η)
      (fun i j => by
        simpa only [Matrix.smul_apply, smul_eq_mul] using (hm1 i j).const_mul (-1 : ℝ))
      hc1 (by rw [gram_energy_smul]; simpa using hm2) (hc2.trans (by linarith)) (fun ω => by simp)
    refine ⟨hfin.1, hfin.2.trans (le_of_eq ?_)⟩
    rw [hηdef]
    field_simp
    ring
  refine gram_tendstoInL2_of_energy (fun i j => by simp) ?_ fun ε hε => ?_
  · exact (key 1 one_pos).mono fun n hn => hn.1
  · exact (key ε hε).mono fun n hn => by simpa only [sub_zero] using hn.2

end MatrixChaos
