module

public import MatrixChaos.Common.Ito.Sum.Estimate
public import MatrixChaos.Common.Ito.Unique.Ball
public import MatrixChaos.Common.Ito.Unique.Fatou
public import MatrixChaos.Common.Ito.Unique.Gronwall
public import MatrixChaos.Frozen.Defs.stochSum
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Ito.Sum.Convergence
import MatrixChaos.Common.Ito.Sum.Grid
import MatrixChaos.Common.Law.Convergence

/-! # Pathwise uniqueness of `D_t = ∫_0^t dB D`: the left-multiplication form

If `D` is continuous, adapted, and its Itô sums `∑ ΔB_j D(s_j)` converge in probability to `D_t` for
every `t ≤ Λ`, then `D = 0` up to indistinguishability (06:12, "has a unique solution").

Route (no stopping time).  With `A_s = {sup_{u ≤ s}|D_u|_F ≤ n}` (`itoPathBall`), the sums
`M_N = ∑_j ΔB_j 1_{A(s_j)} D(s_j)` have `𝓕 s_j`-measurable bounded coefficients, so the energy bound
`itoSum_mul_energy_le` gives `E|M_N|² ≤ κ (t/N) ∑_j F(s_j)` with `F(s) = E|1_{A(s)} D_s|²`; on `A(t)` the sum
`M_N` is the Itô sum of `D`, so Fatou along a dyadic subsequence gives `F(t) ≤ κ (t/N) ∑_j F(s_j) + ε`, and
the grid Gronwall lemma gives `F = 0`.
-/

public section
open MeasureTheory ProbabilityTheory Filter Matrix Finset Topology
open scoped NNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {Λ : ℝ≥0} {C₀ : ℝ}
  {B D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- The Itô sum of `D` with the integrand cut off by the predictable events `A(s_j)`. -/
private noncomputable def itoUniqueGrid (B D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (n : ℕ)
    (t : ℝ≥0) (N : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k ∈ range N, (B (((k + 1 : ℕ) : ℝ≥0) * t / N) ω - B ((k : ℝ≥0) * t / N) ω) *
    (itoPathBall D n ((k : ℝ≥0) * t / N)).indicator (D ((k : ℝ≥0) * t / N)) ω

private theorem itoUniqueGrid_eq {n : ℕ} {t : ℝ≥0} (N : ℕ) {ω : Ω} (hω : ω ∈ itoPathBall D n t) :
    itoUniqueGrid B D n t N ω = stochSum 0 B (fun _ _ => 1) D 0 t N ω := by
  rw [stochSum_zero_one_left, itoUniqueGrid]
  refine sum_congr rfl fun k hk => ?_
  rw [Set.indicator_of_mem (itoPathBall_anti (itoSum_grid_le (mem_range.1 hk).le) hω)]
  push_cast
  rfl

private theorem itoUnique_memLp_indicator [IsFiniteMeasure P] (n : ℕ) {s : ℝ≥0} (hs : s ≤ Λ)
    (hDa : ∀ t ≤ Λ, Measurable[𝓕 t] (D t)) (hDc : ∀ ω, ContinuousOn (fun s => D s ω) (Set.Iic Λ)) :
    (∀ ω, frobNorm ((itoPathBall D n s).indicator (D s) ω) ≤ n) ∧
      ∀ i j, MemLp (fun ω => (itoPathBall D n s).indicator (D s) ω i j) 2 P := by
  have hb : ∀ ω, frobNorm ((itoPathBall D n s).indicator (D s) ω) ≤ n := fun ω => by
    by_cases h : ω ∈ itoPathBall D n s
    · rw [Set.indicator_of_mem h]; exact h s le_rfl
    · rw [Set.indicator_of_notMem h]
      have : frobNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by simp [frobNorm, frob_eq_sum_entries]
      simp [this]
  refine ⟨hb, fun i j => MemLp.of_bound ?_ n (.of_forall fun ω => ?_)⟩
  · have hm : Measurable ((itoPathBall D n s).indicator (D s)) :=
      ((hDa s hs).mono (𝓕.le s) le_rfl).indicator
        (𝓕.le s _ (measurableSet_itoPathBall hDa hDc n hs))
    exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hm |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact (abs_apply_le_frobNorm _ i j).trans (hb ω)

private theorem itoUnique_nonneg (hB : IsEulerDriver P Λ C₀ B Sig) : 0 ≤ (d : ℝ) ^ 2 * C₀ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans
      (hB.sig_bound 0 ⟨le_rfl, Λ.coe_nonneg⟩ ⟨0, hd⟩ ⟨0, hd⟩ ⟨0, hd⟩ ⟨0, hd⟩))

private theorem itoUnique_grid_energy [IsProbabilityMeasure P] (hB : IsEulerDriver P Λ C₀ B Sig)
    (hBa : ∀ t ≤ Λ, Measurable[𝓕 t] (B t))
    (hind : ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
    (hDa : ∀ t ≤ Λ, Measurable[𝓕 t] (D t)) (hDc : ∀ ω, ContinuousOn (fun s => D s ω) (Set.Iic Λ))
    (n : ℕ) {t : ℝ≥0} (ht : t ≤ Λ) {N : ℕ} (hN : 0 < N) :
    (∀ i j, MemLp (fun ω => itoUniqueGrid B D n t N ω i j) 2 P) ∧
      EulerL2.energy P (itoUniqueGrid B D n t N) ≤ (d : ℝ) ^ 2 * C₀ * ((t : ℝ) / N *
        ∑ k ∈ range N, EulerL2.energy P ((itoPathBall D n ((k : ℝ≥0) * t / N)).indicator
          (D ((k : ℝ≥0) * t / N)))) := by
  have hle (k : ℕ) (hk : k ≤ N) : (k : ℝ≥0) * t / N ≤ Λ := (itoSum_grid_le hk).trans ht
  have hN' : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  obtain ⟨h1, h2⟩ := itoSum_mul_energy_le hB hBa hind (τ := fun k : ℕ => (k : ℝ≥0) * t / N)
    (fun a b hab => by
      dsimp only
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) zero_le)
        zero_le) N (by simpa [mul_div_cancel_left₀ _ hN'] using ht)
    (fun k ω => (itoPathBall D n ((k : ℝ≥0) * t / N)).indicator (D ((k : ℝ≥0) * t / N)) ω)
    (fun k hk => (hDa _ (hle k hk.le)).indicator (measurableSet_itoPathBall hDa hDc n (hle k hk.le)))
    (fun k hk => (itoUnique_memLp_indicator n (hle k hk.le) hDa hDc).2)
  refine ⟨h1, h2.trans_eq ?_⟩
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have := itoSum_grid_length t N k
  rw [this]
  ring

/-- **Pathwise uniqueness, left form.**  A continuous adapted `D` whose Itô sums `∑ ΔB_j D(s_j)` over
the dyadic grids converge in probability to `D_t` for every `t ≤ Λ` vanishes identically, almost
surely. -/
theorem itoUnique_ae_eq_zero (hB : IsEulerDriver P Λ C₀ B Sig)
    (hBa : ∀ t ≤ Λ, Measurable[𝓕 t] (B t))
    (hind : ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
    (hDa : ∀ t ≤ Λ, Measurable[𝓕 t] (D t)) (hDc : ∀ ω, ContinuousOn (fun s => D s ω) (Set.Iic Λ))
    (hD : ∀ t ≤ Λ, ∀ i j, TendstoInMeasure P
      (fun m ω => stochSum 0 B (fun _ _ => 1) D 0 t (2 ^ m) ω i j) atTop (fun ω => D t ω i j)) :
    ∀ᵐ ω ∂P, ∀ t ≤ Λ, D t ω = 0 := by
  have hP := hB.isProbabilityMeasure
  have hc := itoUnique_nonneg hB
  have hF : ∀ n : ℕ, ∀ t ≤ Λ,
      EulerL2.energy P ((itoPathBall D n t).indicator (D t)) = 0 := by
    intro n
    refine itoUnique_gronwall (K := (n : ℝ) ^ 2) hc (fun t _ => EulerL2.energy_nonneg _)
      (fun t ht => ?_) fun t ht ε hε => ?_
    · obtain ⟨hb, -⟩ := itoUnique_memLp_indicator (P := P) n ht hDa hDc
      rw [EulerL2.energy]
      calc _ ≤ ∫ _ : Ω, (n : ℝ) ^ 2 ∂P := integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
            (integrable_const _) (.of_forall fun ω =>
              pow_le_pow_left₀ (frobNorm_nonneg _) (hb ω) 2)
        _ = _ := by simp
    · have hpi : TendstoInMeasure P
          (fun m ω => Matrix.of.symm (stochSum 0 B (fun _ _ => 1) D 0 t (2 ^ m) ω)) atTop
          (fun ω => Matrix.of.symm (D t ω)) :=
        tendstoInMeasure_pi (E := fun _ : Fin d => Fin d → ℝ) fun i =>
          tendstoInMeasure_pi (E := fun _ : Fin d => ℝ) fun j => hD t ht i j
      obtain ⟨ns, hns, hae⟩ := hpi.exists_seq_tendsto_ae
      obtain ⟨-, hY⟩ := itoUnique_memLp_indicator (P := P) n ht hDa hDc
      have hmeas : Measurable (D t) := (hDa t ht).mono (𝓕.le t) le_rfl
      obtain ⟨k, hk⟩ := itoUnique_energy_indicator_le (A := itoPathBall D n t)
        (X := fun k => itoUniqueGrid B D n t (2 ^ ns k)) (Y := D t) (K := n)
        (fun k => (itoUnique_grid_energy hB hBa hind hDa hDc n ht (Nat.two_pow_pos _)).1)
        hmeas (𝓕.le t _ (measurableSet_itoPathBall hDa hDc n ht)) (fun ω hω => hω t le_rfl)
        (by
          filter_upwards [hae] with ω hω hmem
          exact hω.congr fun k => (itoUniqueGrid_eq (2 ^ ns k) hmem).symm) hε
      refine ⟨2 ^ ns k, Nat.two_pow_pos _, hk.trans ?_⟩
      have := (itoUnique_grid_energy hB hBa hind hDa hDc n ht (Nat.two_pow_pos (ns k))).2
      push_cast at this ⊢
      linarith
  have hD0 : ∀ t ≤ Λ, ∀ᵐ ω ∂P, D t ω = 0 := by
    intro t ht
    have hn (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ itoPathBall D n t → D t ω = 0 := by
      obtain ⟨hb, hY⟩ := itoUnique_memLp_indicator (P := P) n ht hDa hDc
      have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        (EulerL2.integrable_sq_frobNorm hY)).1 (hF n t ht)
      filter_upwards [h0] with ω hω hmem
      rw [Set.indicator_of_mem hmem] at hω
      have : frobNorm (D t ω) = 0 := pow_eq_zero_iff two_ne_zero |>.1 hω
      exact Matrix.ext fun i j => abs_nonpos_iff.1
        ((abs_apply_le_frobNorm _ i j).trans this.le)
    filter_upwards [ae_all_iff.2 hn] with ω hω
    obtain ⟨n, hmem⟩ := exists_mem_itoPathBall hDc ht ω
    exact hω n hmem
  obtain ⟨S, hSc, hSs, hSd⟩ := exists_countable_closure_Iic Λ
  filter_upwards [(ae_ball_iff hSc).2 fun t ht => hD0 t (hSs ht)] with ω hω
  exact forall_mem_of_countable_closure (C := {0}) (hDc ω) isClosed_singleton hSs hSd hω

end MatrixChaos
