module

public import MatrixChaos.Lengths.GramSde.Law.Main.Close
public import MatrixChaos.Lengths.GramSde.Law.Main.Cont
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # The comparator chain converges in probability to the Gram process

`sections/06-pf-brownian.tex:47`. For `δ = T/N` and `t ≤ T`, the comparator `Q_k` at the grid index
`k = ⌊t/δ⌋` converges in probability to `P_t` as `N → ∞`: `Q_k` is close in probability to `P_{kδ}`
(`gramP_gramComp_close`), and `kδ → t` (`tendstoInMeasure_gramP`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

omit [IsProbabilityMeasure P] in
/-- A sequence that is eventually close in probability to a sequence converging in probability
converges in probability to the same limit. -/
theorem tendstoInMeasure_of_close {E : Type*} [NormedAddCommGroup E] {f S : ℕ → Ω → E} {g : Ω → E}
    (h1 : ∀ ε : ℝ, 0 < ε → ∀ ε' : ℝ≥0∞, 0 < ε' → ∀ᶠ N in atTop, P {ω | ε ≤ ‖f N ω - S N ω‖} ≤ ε')
    (h2 : TendstoInMeasure P S atTop g) : TendstoInMeasure P f atTop g := by
  rw [tendstoInMeasure_iff_norm] at h2 ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro ε' hε'
  have hε2 : 0 < ε / 2 := half_pos hε
  have hh := (ENNReal.tendsto_nhds_zero.1 (h2 _ hε2)) (ε' / 2) (ENNReal.half_pos hε'.ne')
  filter_upwards [h1 _ hε2 (ε' / 2) (ENNReal.half_pos hε'.ne'), hh] with N hN hN'
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hN hN').trans (ENNReal.add_halves ε').le))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hω hcon
  linarith [hcon.1, hcon.2, norm_sub_le_norm_sub_add_norm_sub (f N ω) (S N ω) (g ω)]

private theorem tendsto_gridPoint {T : ℝ≥0} (hT : 0 < T) (t : ℝ≥0) :
    Tendsto (fun N : ℕ => (⌊t / (T / N)⌋₊ : ℝ≥0) * (T / N)) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have hδ : Tendsto (fun N : ℕ => ((T / N : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa [NNReal.coe_div] using tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)
  have hlow : Tendsto (fun N : ℕ => (t : ℝ) - ((T / N : ℝ≥0) : ℝ)) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hpos : (T / N : ℝ≥0) ≠ 0 := div_ne_zero hT.ne' (by exact_mod_cast (by omega : N ≠ 0))
    have h2 : t < ((⌊t / (T / N)⌋₊ : ℝ≥0) + 1) * (T / N) := by
      rw [← div_lt_iff₀ (pos_iff_ne_zero.2 hpos)]; exact Nat.lt_floor_add_one _
    have h3 : (t : ℝ) < ((⌊t / (T / N)⌋₊ : ℝ) + 1) * ((T / N : ℝ≥0) : ℝ) := by
      exact_mod_cast h2
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    nlinarith
  · refine .of_forall fun N => ?_
    rcases eq_or_ne (T / N : ℝ≥0) 0 with h0 | h0
    · simp [h0]
    · have h4 : (⌊t / (T / N)⌋₊ : ℝ≥0) * (T / N) ≤ t := by
        calc _ ≤ t / (T / N) * (T / N) := by gcongr; exact Nat.floor_le zero_le
          _ = t := div_mul_cancel₀ _ h0
      exact_mod_cast h4

private theorem norm_ofSymm_le_frobNorm (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖Matrix.of.symm A‖ ≤ frobNorm A :=
  (pi_norm_le_iff_of_nonneg (frobNorm_nonneg _)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (frobNorm_nonneg _)).2 fun j => by
      simpa using abs_apply_le_frobNorm A i j

/-- **The comparator chain at the grid index `⌊t/δ⌋` converges in probability to `P_t`.** -/
theorem tendstoInMeasure_gramComp (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {T t : ℝ≥0} (hT : 0 < T) (ht : t ≤ T) :
    TendstoInMeasure P (fun (N : ℕ) ω => Matrix.of.symm (gramComp hG β
      (gramPhi β P (gramDS G 0 (T / N))) (T / N) (gramP hG β 0) ⌊t / (T / N)⌋₊ ω)) atTop
      (fun ω => Matrix.of.symm (gramP hG β t ω)) := by
  refine tendstoInMeasure_of_close ?_ (tendstoInMeasure_gramP hG β (tendsto_gridPoint hT t))
  intro ε hε ε' hε'
  filter_upwards [gramP_gramComp_close hd hS hΩ hG β hT hε' hε, eventually_ge_atTop 1]
    with N hN hN1
  have hk : ⌊t / (T / N)⌋₊ ≤ N := by
    refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ (div_pos hT (by exact_mod_cast hN1))]
    calc t ≤ T := ht
      _ = N * (T / N) := by field_simp
  refine (measure_mono fun ω hω => ?_).trans (hN _ hk)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  rw [norm_sub_rev]
  exact norm_ofSymm_le_frobNorm _

end MatrixChaos
