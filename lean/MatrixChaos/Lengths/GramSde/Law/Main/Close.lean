module

public import MatrixChaos.Lengths.GramSde.Law.Main.Energy
public import MatrixChaos.Lengths.GramSde.Law.Hyp2.Joint
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Common.Law.Convergence

/-! # The grid chain `P_{kδ}` and the comparator chain `Q_k` are close in probability

`sections/06-pf-brownian.tex:47`. Localize on the joint box event (`gramChain_tail_joint`,
probability of the complement `≤ ε/2` for all meshes) and apply Chebyshev to the localized `L²`
bound `E|1_{A_k}(P_{kδ} - Q_k)|² ≤ Cδ` (`gramP_gramComp_energy_le`): for `δ = T/N` and `N` large,
`P(|P_{kδ} - Q_k| ≥ η) ≤ ε` for all `k ≤ N` at once.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open MatrixChaos.EulerL2
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- `P_0 = 1` almost surely. -/
theorem gramP_zero_ae (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) :
    gramP hG β 0 =ᵐ[P] fun _ => 1 := by
  have h : (fun ω => leftBrownian hG β 0 ω) =ᵐ[P] fun _ => 1 := by
    refine (leftBrownian_spec hG β 0).1.ae_eq ?_
    refine ⟨fun i j => memLp_const _, fun i j => ?_⟩
    simp [eulerProduct_eq_eulerProd]
  filter_upwards [h] with ω hω
  simp [gramP, hω]

/-- **The grid chain and the comparator chain are close in probability, uniformly in `k ≤ N`.** -/
theorem gramP_gramComp_close (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {T : ℝ≥0} (hT : 0 < T) {ε : ℝ≥0∞} (hε : 0 < ε) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
      P {ω | η ≤ frobNorm (gramP hG β (k * (T / N)) ω -
        gramComp hG β (gramPhi β P (gramDS G 0 (T / N))) (T / N) (gramP hG β 0) k ω)} ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨n, hn, Hn⟩ := gramChain_tail_joint hd hG β hT hε2 (gramP_zero_ae hG β)
  obtain ⟨C, HC⟩ := gramP_gramComp_energy_le hd hS hΩ hG β T hn
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (C * ((T / N : ℝ≥0) : ℝ) / η ^ 2)) atTop (nhds 0) := by
    have h0 := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (C * T / η ^ 2))
    simp only [ENNReal.ofReal_zero] at h0
    refine h0.congr fun N => ?_
    congr 1
    push_cast
    ring
  filter_upwards [HC, hlim.eventually (gt_mem_nhds hε2), eventually_ge_atTop 1] with N hN hlt hN1 k hk
  obtain ⟨hint, hen⟩ := hN k hk
  set A := gramChainEvent n (fun j : ℕ => gramP hG β (j * (T / N)))
    (gramComp hG β (gramPhi β P (gramDS G 0 (T / N))) (T / N) (gramP hG β 0)) with hA
  set g : Ω → ℝ := fun ω => frobNorm ((A k).indicator (fun ω => gramP hG β (k * (T / N)) ω -
    gramComp hG β (gramPhi β P (gramDS G 0 (T / N))) (T / N) (gramP hG β 0) k ω) ω) ^ 2 with hg
  have hsub : {ω | η ≤ frobNorm (gramP hG β (k * (T / N)) ω -
      gramComp hG β (gramPhi β P (gramDS G 0 (T / N))) (T / N) (gramP hG β 0) k ω)} ⊆
      (A N)ᶜ ∪ {ω | η ^ 2 ≤ g ω} := by
    intro ω hω
    by_cases hAN : ω ∈ A N
    · right
      have hAk : ω ∈ A k := gramChainEvent_anti hk hAN
      simp only [hg, Set.mem_ofPred_eq, Set.indicator_of_mem hAk]
      exact pow_le_pow_left₀ hη.le hω 2
    · exact Or.inl hAN
  have hmark : P {ω | η ^ 2 ≤ g ω} ≤ ENNReal.ofReal (C * ((T / N : ℝ≥0) : ℝ) / η ^ 2) := by
    have h := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := g) (.of_forall fun _ => sq_nonneg _)
      hint (η ^ 2)
    rw [← ofReal_measureReal (measure_ne_top P _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h.trans hen
  calc _ ≤ P (A N)ᶜ + P {ω | η ^ 2 ≤ g ω} := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ε / 2 + ε / 2 := add_le_add (Hn n le_rfl N hN1) (hmark.trans hlt.le)
    _ = ε := ENNReal.add_halves ε

end MatrixChaos
