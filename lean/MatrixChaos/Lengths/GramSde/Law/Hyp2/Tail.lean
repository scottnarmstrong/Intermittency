module

public import MatrixChaos.Lengths.GramSde.Law.Hyp2.Mart
public import MatrixChaos.Lengths.GramSde.Law.Chain
import MatrixChaos.Lengths.GramSde.Law.Hyp2.Box
import MatrixChaos.Lengths.GramSde.Law.Hyp.Diff
import MatrixChaos.Brownian.Mesh.Normalization
import MatrixChaos.Common.Gaussian.Law
import MatrixChaos.Lengths.GramSde.Eq.Sym
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The `Q`-side tail: the comparator grid chain stays in a box, uniformly in the mesh

`sections/06-pf-brownian.tex:47`. For the mesh `δ = T/N`: `φ(δ) ≤ 1 + Dδ` (`meshMean_sub_one_le`) so
`det Q_k = φ^{-dk} ≥ e^{-DdT}` for `k ≤ N`; `tr Q_k` is a nonnegative martingale of mean `d`
(`martingale_trace_gramComp`), so by Doob `P(sup_{k ≤ N} tr Q_k ≥ L) ≤ d/L`; and
`λ_min Q ≥ det Q / tr Q^{d-1}` (`mem_gramBox_of_trace_det`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal ENNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- `φ(T/N)^{-dk} ≥ e^{-DdT}` for `k ≤ N`, `N > 0`. -/
private theorem exists_phi_inv_pow_ge (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (T : ℝ≥0) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N → ∀ k ≤ N,
      c ≤ (gramPhi β P (gramDS G 0 (T / N)))⁻¹ ^ (d * k) := by
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ) (gramSym G) P :=
    (isSlBrownian_gramSym hG).gaussian
  have hX : HasGaussianLaw (fun ω => (2 * β) • gramSym G 1 ω) P :=
    (hg.smul fun _ => 2 * β).hasGaussianLaw_eval 1
  have hW := hX.integrable_exp_frobNorm (Real.sqrt (T : ℝ) + 2)
  set D := ∫ ω, Real.exp ((Real.sqrt (T : ℝ) + 2) * frobNorm ((2 * β) • gramSym G 1 ω)) ∂P with hD
  have hD0 : 0 ≤ D := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨Real.exp (-(D * d * T)), Real.exp_pos _, fun N hN k hk => ?_⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set φ := gramPhi β P (gramDS G 0 (T / N)) with hφ
  have hφ0 : 0 < φ := by rw [hφ, ← gramPhi_gramDS hG β 0 (T / N)]; exact gramPhi_pos hG β 0 _
  have hφm : φ = meshMean P (gramSym G) (2 * β) T N := gramPhi_eq_meshMean hG β T N
  have hm := Brownian.Mesh.meshMean_sub_one_le hd (isSlBrownian_gramSym hG) (2 * β) T N hW
  have hle : φ ≤ 1 + D * ((T / N : ℝ≥0) : ℝ) := by
    rw [hφm]; linarith [(abs_le.1 hm).2]
  have hδN : ((T / N : ℝ≥0) : ℝ) * N = T := by
    rw [NNReal.coe_div, NNReal.coe_natCast]; field_simp
  have hδ0 : 0 ≤ D * ((T / N : ℝ≥0) : ℝ) := mul_nonneg hD0 (NNReal.coe_nonneg _)
  have h1 : φ ^ (d * k) ≤ Real.exp (D * d * T) := by
    calc φ ^ (d * k) ≤ (1 + D * ((T / N : ℝ≥0) : ℝ)) ^ (d * k) := pow_le_pow_left₀ hφ0.le hle _
      _ ≤ (1 + D * ((T / N : ℝ≥0) : ℝ)) ^ (d * N) :=
          pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left d hk)
      _ ≤ Real.exp (D * ((T / N : ℝ≥0) : ℝ)) ^ (d * N) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (D * ((T / N : ℝ≥0) : ℝ))]) _
      _ = Real.exp (D * d * T) := by
          rw [← Real.exp_nat_mul, ← hδN]; push_cast; ring_nf
  rw [Real.exp_neg, inv_pow]
  exact inv_anti₀ (pow_pos hφ0 _) h1

/-- **Doob for `tr Q_k`.**  `P(sup_{k ≤ N} tr Q_k ≥ L) ≤ d / L`. -/
private theorem measure_sup_trace_le (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (δ : ℝ≥0)
    (N : ℕ) {L : ℝ≥0} (hL : 0 < L) :
    P {ω | (L : ℝ) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k =>
      (gramComp hG β (gramPhi β P (gramDS G 0 δ)) δ (fun _ => 1) k ω).trace} ≤ d / L := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hφ : 0 < gramPhi β P (gramDS G 0 δ) := by
    rw [← gramPhi_gramDS hG β 0 δ]; exact gramPhi_pos hG β 0 δ
  have hM := martingale_trace_gramComp hd hG β δ
  have hnn : 0 ≤ fun (k : ℕ) ω => (gramComp hG β (gramPhi β P (gramDS G 0 δ)) δ
      (fun _ => 1) k ω).trace := fun k ω =>
    (gramComp_posSemidef_det hG β hφ δ (Q0 := fun _ => 1) (ω := ω) rfl k).1.trace_nonneg
  have h := maximal_ineq hM.submartingale hnn (ε := L) N
  have hI : ∫ ω, (gramComp hG β (gramPhi β P (gramDS G 0 δ)) δ (fun _ => 1) N ω).trace ∂P = d := by
    have := hM.setIntegral_eq (Nat.zero_le N) MeasurableSet.univ
    simp only [Measure.restrict_univ] at this
    rw [← this]; simp [gramComp]
  refine (ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hL.ne')) (Or.inl ENNReal.coe_ne_top)).2 ?_
  rw [mul_comm]
  refine h.trans ((ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_natCast d))
  exact (setIntegral_le_integral (hM.integrable N) (.of_forall fun ω =>
    (gramComp_posSemidef_det hG β hφ δ (Q0 := fun _ => 1) (ω := ω) rfl N).1.trace_nonneg)).trans_eq hI

/-- **Tail of the `Q`-side grid chain.**  For every `ε > 0` there is `n₀` such that for all `n ≥ n₀`
and every mesh `δ = T/N`, the comparator chain `Q_k`, `k ≤ N`, leaves `gramBox n` with probability at
most `ε`.  The chain may start at any `Q0 = 1` a.s. -/
theorem gramComp_chain_tail (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (T : ℝ≥0)
    {ε : ℝ≥0∞} (hε : 0 < ε) {Q0 : Ω → Matrix (Fin d) (Fin d) ℝ} (hQ0 : Q0 =ᵐ[P] fun _ => 1) :
    ∃ n₀ : ℝ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ N : ℕ, 0 < N →
      P (gramChainEvent n (gramComp hG β (gramPhi β P (gramDS G 0 (T / N))) (T / N) Q0)
        (gramComp hG β (gramPhi β P (gramDS G 0 (T / N))) (T / N) Q0) N)ᶜ ≤ ε := by
  obtain ⟨c, hc, hdet⟩ := exists_phi_inv_pow_ge hd hG β T
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact ⟨1, one_pos, fun _ _ _ _ => le_top⟩
  lift ε to ℝ≥0 using hεt
  have hd0 : (0 : ℝ≥0) < d := by exact_mod_cast (by omega : 0 < d)
  have hε0 : 0 < ε := by exact_mod_cast hε
  set L : ℝ≥0 := d / ε with hLdef
  have hL : 0 < L := div_pos hd0 hε0
  refine ⟨max (max (L : ℝ) 1) ((L : ℝ) ^ (d - 1) / c), lt_of_lt_of_le one_pos
    ((le_max_right _ _).trans (le_max_left _ _)), fun n hn N hN => ?_⟩
  have hn1 : (L : ℝ) ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2 : (L : ℝ) ^ (d - 1) / c ≤ n := (le_max_right _ _).trans hn
  set φ := gramPhi β P (gramDS G 0 (T / N)) with hφdef
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hφ : 0 < φ := by rw [hφdef, ← gramPhi_gramDS hG β 0 (T / N)]; exact gramPhi_pos hG β 0 _
  have hae : ∀ᵐ ω ∂P, ∀ k, gramComp hG β φ (T / N) Q0 k ω = gramComp hG β φ (T / N) (fun _ => 1) k ω := by
    refine ae_all_iff.2 fun k => ?_
    induction k with
    | zero => exact hQ0
    | succ k ih => filter_upwards [ih] with ω h; simp only [gramComp, h]
  refine le_trans (measure_mono_ae ?_) ((measure_sup_trace_le hd hG β (T / N) N hL).trans ?_)
  · filter_upwards [hae] with ω hω hω'
    by_contra hlt
    rw [not_le, Finset.sup'_lt_iff] at hlt
    refine hω' fun j hj => ?_
    have hj' : j ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
    obtain ⟨hP, hD⟩ := gramComp_posSemidef_det hG β hφ (T / N) (Q0 := fun _ => 1) (ω := ω) rfl j
    have hb : gramComp hG β φ (T / N) Q0 j ω ∈ gramBox n := by
      rw [hω j]
      exact mem_gramBox_of_trace_det hP hc (by exact_mod_cast hL) (hlt j hj').le
        (hD ▸ hdet N hN j hj) hn1 hn2
    exact ⟨hb, hb⟩
  · rw [hLdef]
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_div_cancel₀ _ hε0.ne']

end MatrixChaos
