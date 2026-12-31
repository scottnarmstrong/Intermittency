module

public import MatrixChaos.Lengths.GramSde.Law.Hyp2.Tail
public import MatrixChaos.Lengths.GramSde.Law.Tail.Grid

/-! # The joint grid chain `(P_{kδ}, Q_k)` stays in a box, uniformly in the mesh

`sections/06-pf-brownian.tex:47`. Combination of the `P`-side tail (`gramChain_tail`) and the `Q`-side tail
(`gramComp_chain_tail`) through `compl_gramChainEvent_subset`: for the mesh `δ = T/N` the pair of chains
`(P_{kδ}, Q_k)`, `k ≤ N`, leaves `gramBox n` with probability at most `ε` for all `n ≥ n₀(ε)` and all `N ≥ 1`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- **Joint tail of the grid chains** `(P_{kδ}, Q_k)`, `δ = T/N`. -/
theorem gramChain_tail_joint (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {T : ℝ≥0}
    (hT : 0 < T) {ε : ℝ≥0∞} (hε : 0 < ε) {Q0 : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hQ0 : Q0 =ᵐ[P] fun _ => 1) :
    ∃ n₀ : ℝ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ N : ℕ, 0 < N →
      P (gramChainEvent n (fun (j : ℕ) => gramP hG β (j * (T / N)))
        (gramComp hG β (gramPhi β P (gramDS G 0 (T / N))) (T / N) Q0) N)ᶜ ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨n₁, h₁, H₁⟩ := gramChain_tail hd hG β T hε2
  obtain ⟨n₂, h₂, H₂⟩ := gramComp_chain_tail hd hG β T hε2 hQ0
  refine ⟨max n₁ n₂, lt_max_of_lt_left h₁, fun n hn N hN => ?_⟩
  have hδ : (0 : ℝ≥0) < T / N := div_pos hT (by exact_mod_cast hN)
  have hfl : ⌊T / (T / (N : ℝ≥0))⌋₊ = N := by
    rw [div_div_cancel₀ hT.ne']; simp
  refine (measure_mono (compl_gramChainEvent_subset _ _ _ _)).trans
    ((measure_union_le _ _).trans ?_)
  refine le_trans (add_le_add ?_ (H₂ n ((le_max_right _ _).trans hn) N hN)) (ENNReal.add_halves ε).le
  simpa only [hfl] using H₁ n ((le_max_left _ _).trans hn) (T / N) hδ

end MatrixChaos
