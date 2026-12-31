module

public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Lengths.GramSde.Unique.Event
public import MatrixChaos.Lengths.GramSde.Unique.Sqrt
public import MatrixChaos.Lengths.GramSde.Unique.Sum
import MatrixChaos.Common.Ito.Sum.Convergence
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # The localized grid sum of the difference of two solutions

For two solutions `R, R'` and the event `A(s) = gramEvent n R R' s`, the grid sum
`G_N = ∑_k 1_{A(s_k)} 2β [E_k ΔS_k √R_k + √R'_k ΔS_k E_k]` (`E = √R - √R'`) equals the difference of the
Itô sums of `R` and `R'` on `A(t)` (the algebra `a Δ a - b Δ b = (a-b)Δ a + b Δ(a-b)`), and by the
isometry `gramSum_energy_le` and the Lipschitz bound `gramSqrt_sq_sub_le` its energy is at most
`c_n (t/N) ∑_k E|1_{A(s_k)} (R - R')(s_k)|²`.
-/

public section
open MeasureTheory ProbabilityTheory Filter Matrix Finset
open scoped NNReal MatrixOrder

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {Λ : ℝ≥0} {C₀ : ℝ}
  {S R R' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- The Itô sum at parameter `0` as an explicit sum over the grid `k t / N`. -/
theorem gramSum_stochSum_zero (B Zl Zr : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (N : ℕ)
    (ω : Ω) : stochSum 0 B Zl Zr 0 t N ω = ∑ k ∈ range N,
      Zl ((k : ℝ≥0) * t / N) ω * (B (((k + 1 : ℕ) : ℝ≥0) * t / N) ω - B ((k : ℝ≥0) * t / N) ω) *
        Zr ((k : ℝ≥0) * t / N) ω := by
  simp only [stochSum, tsub_zero, zero_add, one_smul, zero_smul, add_zero]
  push_cast
  rfl

/-- The Frobenius norm of a difference. -/
theorem gramLocal_frobNorm_sub_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  have h := frobNorm_add_le A ((-1 : ℝ) • B)
  rw [frobNorm_smul_eq, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h
  exact h

/-- The two pointwise bounds `|X|²|Y|² ≤ β² d n² |R - R'|²` on the box. -/
private theorem gramLocal_pointwise {A B : Matrix (Fin d) (Fin d) ℝ} {n : ℝ} (hn : 0 < n) (β : ℝ)
    (hA : A ∈ gramBox n) (hB : B ∈ gramBox n) :
    frobNorm ((2 * β) • (CFC.sqrt A - CFC.sqrt B)) ^ 2 * frobNorm (CFC.sqrt A) ^ 2 ≤
        β ^ 2 * d * n ^ 2 * frobNorm (A - B) ^ 2 ∧
      frobNorm ((2 * β) • CFC.sqrt B) ^ 2 * frobNorm (CFC.sqrt A - CFC.sqrt B) ^ 2 ≤
        β ^ 2 * d * n ^ 2 * frobNorm (A - B) ^ 2 := by
  have hA0 : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ A :=
    (smul_nonneg (inv_nonneg.2 hn.le) zero_le_one).trans hA.1
  have hB0 : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ B :=
    (smul_nonneg (inv_nonneg.2 hn.le) zero_le_one).trans hB.1
  have hE := gramSqrt_sq_sub_le hn hA.1 hB.1
  have hsA := (gramSqrt_frobNorm_sq_le hA0).trans (mul_le_mul_of_nonneg_left hA.2 (Nat.cast_nonneg d))
  have hsB := (gramSqrt_frobNorm_sq_le hB0).trans (mul_le_mul_of_nonneg_left hB.2 (Nat.cast_nonneg d))
  simp only [frobNorm_smul_eq, mul_pow, sq_abs]
  have h2 : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [h2]
  have e0 := sq_nonneg (frobNorm (CFC.sqrt A - CFC.sqrt B))
  have e1 := sq_nonneg (frobNorm (CFC.sqrt A))
  have e2 := sq_nonneg (frobNorm (CFC.sqrt B))
  have hβ := sq_nonneg β
  constructor
  · calc _ = 4 * β ^ 2 * (frobNorm (CFC.sqrt A - CFC.sqrt B) ^ 2 * frobNorm (CFC.sqrt A) ^ 2) := by ring
      _ ≤ 4 * β ^ 2 * (n / 4 * frobNorm (A - B) ^ 2 * (d * n)) := by gcongr
      _ = _ := by ring
  · calc _ = 4 * β ^ 2 * (frobNorm (CFC.sqrt B) ^ 2 * frobNorm (CFC.sqrt A - CFC.sqrt B) ^ 2) := by ring
      _ ≤ 4 * β ^ 2 * ((d * n) * (n / 4 * frobNorm (A - B) ^ 2)) := by gcongr
      _ = _ := by ring

open EulerL2 in
/-- **The localized grid sum.**  See the module docstring. -/
theorem gramLocal_exists (hS : IsEulerDriver P Λ C₀ S Sig)
    (hSa : ∀ t ≤ Λ, Measurable[𝓕 t] (S t))
    (hind : ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ →
      Indep (MeasurableSpace.comap (fun ω => S t ω - S s ω) inferInstance) (𝓕 s) P)
    (β : ℝ) (hRa : ∀ t, Measurable[𝓕 t] (R t)) (hR'a : ∀ t, Measurable[𝓕 t] (R' t))
    (hRc : ∀ ω, Continuous fun t => R t ω) (hR'c : ∀ ω, Continuous fun t => R' t ω)
    {n : ℝ} (hn : 0 < n) {t : ℝ≥0} (ht : t ≤ Λ) {N : ℕ} (hN : 0 < N) :
    ∃ G : Ω → Matrix (Fin d) (Fin d) ℝ, (∀ i j, MemLp (fun ω => G ω i j) 2 P) ∧
      energy P G ≤ 4 * (β ^ 2 * d * n ^ 2) * varianceRate d C₀ *
        ((t : ℝ) / N * ∑ k ∈ range N, energy P ((gramEvent n R R' ((k : ℝ≥0) * t / N)).indicator
          (fun ω => R ((k : ℝ≥0) * t / N) ω - R' ((k : ℝ≥0) * t / N) ω))) ∧
      ∀ ω ∈ gramEvent n R R' t, G ω =
        stochSum 0 S (fun u ω => (2 * β) • CFC.sqrt (R u ω)) (fun u ω => CFC.sqrt (R u ω))
          0 t N ω -
        stochSum 0 S (fun u ω => (2 * β) • CFC.sqrt (R' u ω)) (fun u ω => CFC.sqrt (R' u ω))
          0 t N ω := by
  have := hS.isProbabilityMeasure
  have hN' : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  let τ : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * t / N
  have hτ : Monotone τ := fun a b hab =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) zero_le) zero_le
  have hτN : τ N ≤ Λ := (itoSum_grid_le le_rfl).trans ht
  let A (k : ℕ) : Set Ω := gramEvent n R R' (τ k)
  have hA (k : ℕ) : MeasurableSet[𝓕 (τ k)] (A k) := measurableSet_gramEvent hRa hR'a hRc hR'c n (τ k)
  have hrt (k : ℕ) := gramSqrt_measurable (hRa (τ k))
  have hrt' (k : ℕ) := gramSqrt_measurable (hR'a (τ k))
  let X₁ (k : ℕ) : Ω → Matrix (Fin d) (Fin d) ℝ :=
    (A k).indicator fun ω => (2 * β) • (CFC.sqrt (R (τ k) ω) - CFC.sqrt (R' (τ k) ω))
  let Y₁ (k : ℕ) : Ω → Matrix (Fin d) (Fin d) ℝ := (A k).indicator fun ω => CFC.sqrt (R (τ k) ω)
  let X₂ (k : ℕ) : Ω → Matrix (Fin d) (Fin d) ℝ :=
    (A k).indicator fun ω => (2 * β) • CFC.sqrt (R' (τ k) ω)
  let Y₂ (k : ℕ) : Ω → Matrix (Fin d) (Fin d) ℝ :=
    (A k).indicator fun ω => CFC.sqrt (R (τ k) ω) - CFC.sqrt (R' (τ k) ω)
  let Z (k : ℕ) : Ω → Matrix (Fin d) (Fin d) ℝ := (A k).indicator fun ω => R (τ k) ω - R' (τ k) ω
  have hK : 0 ≤ β ^ 2 * d * n ^ 2 := by positivity
  have hZa (k : ℕ) : Measurable[𝓕 (τ k)] (Z k) :=
    (euler_measurable_sub (hRa _) (hR'a _)).indicator (hA k)
  have hZ₂ (k : ℕ) : ∀ i j, MemLp (fun ω => Z k ω i j) 2 P := fun i j => by
    refine MemLp.of_bound (((hZa k).mono (𝓕.le _) le_rfl).eval_matrix.aestronglyMeasurable) (2 * n)
      (.of_forall fun ω => ?_)
    by_cases hω : ω ∈ A k
    · have h := hω (τ k) le_rfl
      simp only [Z, Set.indicator_of_mem hω, Real.norm_eq_abs]
      refine (abs_apply_le_frobNorm _ i j).trans ((gramLocal_frobNorm_sub_le _ _).trans ?_)
      linarith [h.1.2, h.2.2]
    · simp only [Z, Set.indicator_of_notMem hω, Real.norm_eq_abs, Matrix.zero_apply, abs_zero]
      positivity
  have hlen (k : ℕ) : ((τ (k + 1) : ℝ≥0) : ℝ) - (τ k : ℝ) = (t : ℝ) / N := itoSum_grid_length t N k
  have hb (k : ℕ) (ω : Ω) :
      frobNorm (X₁ k ω) ^ 2 * frobNorm (Y₁ k ω) ^ 2 ≤ β ^ 2 * d * n ^ 2 * frobNorm (Z k ω) ^ 2 ∧
      frobNorm (X₂ k ω) ^ 2 * frobNorm (Y₂ k ω) ^ 2 ≤ β ^ 2 * d * n ^ 2 * frobNorm (Z k ω) ^ 2 := by
    by_cases hω : ω ∈ A k
    · simp only [X₁, Y₁, X₂, Y₂, Z, Set.indicator_of_mem hω]
      have h := hω (τ k) le_rfl
      exact gramLocal_pointwise hn β h.1 h.2
    · have h0 : frobNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
        simp [frobNorm, frob_eq_sum_entries]
      simp only [X₁, Y₁, X₂, Y₂, Z, Set.indicator_of_notMem hω, h0]
      simp
  obtain ⟨h1, h2⟩ := gramSum_energy_le hS hSa hind hτ N hτN X₁ Y₁ Z hK
    (fun k _ => ((euler_measurable_sub (hrt k) (hrt' k)).const_smul (2 * β)).indicator (hA k))
    (fun k _ => (hrt k).indicator (hA k)) (fun k _ => hZa k) (fun k _ => hZ₂ k)
    (fun k _ ω => (hb k ω).1)
  obtain ⟨h3, h4⟩ := gramSum_energy_le hS hSa hind hτ N hτN X₂ Y₂ Z hK
    (fun k _ => ((hrt' k).const_smul (2 * β)).indicator (hA k))
    (fun k _ => (euler_measurable_sub (hrt k) (hrt' k)).indicator (hA k)) (fun k _ => hZa k)
    (fun k _ => hZ₂ k) (fun k _ ω => (hb k ω).2)
  refine ⟨fun ω => ∑ k ∈ range N, X₁ k ω * (S (τ (k + 1)) ω - S (τ k) ω) * Y₁ k ω +
      ∑ k ∈ range N, X₂ k ω * (S (τ (k + 1)) ω - S (τ k) ω) * Y₂ k ω,
    fun i j => (h1 i j).add (h3 i j), ?_, ?_⟩
  · have hv := varianceRate_nonneg (d := d) (C₀ := C₀)
    have e : ∑ k ∈ range N, β ^ 2 * d * n ^ 2 *
          (varianceRate d C₀ * (((τ (k + 1) : ℝ≥0) : ℝ) - τ k)) * energy P (Z k) =
        β ^ 2 * d * n ^ 2 * varianceRate d C₀ * ((t : ℝ) / N * ∑ k ∈ range N, energy P (Z k)) := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun k _ => by rw [hlen k]; ring
    rw [e] at h2 h4
    refine (energy_add_le h1 h3).trans ?_
    linarith
  · intro ω hω
    have hmem (k : ℕ) (hk : k ∈ range N) : ω ∈ A k := gramEvent_anti (itoSum_grid_le (mem_range.1 hk).le) hω
    beta_reduce
    rw [gramSum_stochSum_zero, gramSum_stochSum_zero, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    simp only [X₁, Y₁, X₂, Y₂, Set.indicator_of_mem (hmem k hk)]
    simp only [smul_sub, sub_mul, mul_sub]
    abel

end MatrixChaos
