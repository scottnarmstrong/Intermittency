module

public import MatrixChaos.Lengths.GramSde.Law.Hyp.Diff
public import MatrixChaos.Lengths.GramSde.Law.Hyp2.Indep
public import MatrixChaos.Lengths.GramSde.Law.Comp.Chain
public import MatrixChaos.Lengths.GramSde.Law.Chain

/-! # The grid chain `P_{kδ}` and the comparator chain `Q_k` are `O(δ)`-close in `L²`, localized

`sections/06-pf-brownian.tex:47`. On the grid `δ = T/N` take `X_k = P_{kδ}`
(`P_{(k+1)δ} = √P_k R_k √P_k`, `gramP_add_ae`) and `Q_{k+1} = √Q_k R^E_k √Q_k` started at `P_0`,
with `𝒢_k` the augmented past at `kδ`. The hypotheses of `gramChain_energy_le` are the lemmas of
`Law/Hyp` (`E|R - 1|² ≤ C₁δ`, `E|R - R^E|² ≤ C₂δ²`, centred, independent of `𝒢_k`) and of `Law/Hyp2`
(`R - R^E` independent of `𝒢_k`), so `E|1_{A_k}(X_k - Q_k)|² ≤ Cδ` for `k ≤ N`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open MatrixChaos.EulerL2
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- **Localized `L²` closeness of the grid chain and the comparator chain.** -/
theorem gramP_gramComp_energy_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (T : ℝ≥0) {n : ℝ} (hn : 0 < n) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
      Integrable (fun ω => frobNorm ((gramChainEvent n (fun j : ℕ => gramP hG β (j * (T / N)))
        (gramComp hG β (gramPhi β P (gramDS G 0 (T / N))) (T / N) (gramP hG β 0)) k).indicator
          (fun ω => gramP hG β (k * (T / N)) ω -
            gramComp hG β (gramPhi β P (gramDS G 0 (T / N))) (T / N) (gramP hG β 0) k ω) ω) ^ 2) P ∧
      energy P ((gramChainEvent n (fun j : ℕ => gramP hG β (j * (T / N)))
        (gramComp hG β (gramPhi β P (gramDS G 0 (T / N))) (T / N) (gramP hG β 0)) k).indicator
          fun ω => gramP hG β (k * (T / N)) ω -
            gramComp hG β (gramPhi β P (gramDS G 0 (T / N))) (T / N) (gramP hG β 0) k ω) ≤
        C * ((T / N : ℝ≥0) : ℝ) := by
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  obtain ⟨C₁, hC₁, H₁⟩ := exists_energy_gramIncr_sub_one_le hd hS.le hΩ hne hG β T
  obtain ⟨C₂, hC₂, H₂⟩ := exists_energy_gramIncr_sub_comp_le hd hS.le hΩ hne hG β T
  refine ⟨2 * d ^ 2 * n ^ 2 * C₂ * T * Real.exp (2 * d * n ^ 2 * C₁ * T), ?_⟩
  filter_upwards [H₂, eventually_ge_atTop 1] with N hN hN1
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  set δ : ℝ≥0 := T / N with hδ
  have hδT : δ ≤ T := div_le_self zero_le (by exact_mod_cast hN1)
  have hNδ : (N : ℝ) * (δ : ℝ) = T := by
    have : (N : ℝ) ≠ 0 := by positivity
    simp [hδ]; field_simp
  set φ := gramPhi β P (gramDS G 0 δ)
  have hk1 : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ≥0) * δ) = (k : ℝ≥0) * δ + δ := fun k => by push_cast; ring
  have key := gramChain_energy_le (P := P) (gramCompGrid_mono hG δ) (gramCompGrid_le hG δ) hn
    (X := fun j : ℕ => gramP hG β (j * δ)) (Y := gramComp hG β φ δ (gramP hG β 0))
    (R := fun k : ℕ => gramIncr hG β (k * δ) δ)
    (R' := fun k : ℕ => gramCompIncr hG β φ (k * δ) δ) (N := N) (p := C₁ * δ) (q := C₂ * δ ^ 2)
    (fun k _ => measurable_gramP_augmentedFiltration hG β le_rfl)
    (fun k _ => measurable_gramComp hG β φ δ
      (measurable_gramP_augmentedFiltration hG β (by simp)) k)
    (by funext ω; simp [gramComp])
    (fun k _ => by
      filter_upwards [gramP_add_ae hd hG β ((k : ℝ≥0) * δ) δ] with ω hω
      rw [hk1, hω])
    (fun k _ => .of_forall fun ω => rfl)
    (fun k _ => (measurable_gramIncr hG β _ δ).sub_const 1)
    (fun k _ => indep_gramIncr_sub_one hd hG β _ δ)
    (fun k _ => (H₁ _ δ hδT).1)
    (fun k _ i j => integral_gramIncr_sub_one hd hS.le hΩ hne hG β _ δ i j)
    (fun k _ => (hN _).1)
    (fun k _ => indep_gramIncr_sub_comp hd hG β φ _ δ)
    (fun k _ => (hN _).2.1) (fun k _ => (hN _).2.2.1)
    (fun k _ => (H₁ _ δ hδT).2) (fun k _ => (hN _).2.2.2)
  intro k hk
  refine ⟨?_, (key k hk).trans ?_⟩
  · have hXm : ∀ j : ℕ, Measurable (gramP hG β (j * δ)) := fun j =>
      (measurable_gramP_augmentedFiltration hG β le_rfl).mono (gramCompGrid_le hG δ j) le_rfl
    have hYm : ∀ j : ℕ, Measurable (gramComp hG β φ δ (gramP hG β 0) j) := fun j =>
      (measurable_gramComp hG β φ δ (measurable_gramP_augmentedFiltration hG β (by simp)) j).mono
        (gramCompGrid_le hG δ j) le_rfl
    have hA := gramCompGrid_le hG δ k _ (measurableSet_gramChainEvent (gramCompGrid_mono hG δ)
      (X := fun j : ℕ => gramP hG β (j * δ)) (Y := gramComp hG β φ δ (gramP hG β 0))
      (fun j _ => measurable_gramP_augmentedFiltration hG β le_rfl)
      (fun j _ => measurable_gramComp hG β φ δ
        (measurable_gramP_augmentedFiltration hG β (by simp)) j) (n := n) (k := k))
    have hc : Continuous (frobNorm : Matrix (Fin d) (Fin d) ℝ → ℝ) := by
      simpa only [Real.rpow_one] using (continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one)
    refine Integrable.of_bound (C := (2 * n) ^ 2) ?_ (ae_of_all _ fun ω => ?_)
    · exact ((hc.measurable.comp (((hXm k).sub (hYm k)).indicator hA)).pow_const 2).aestronglyMeasurable
    · by_cases hω : ω ∈ gramChainEvent n (fun j : ℕ => gramP hG β (j * δ))
        (gramComp hG β φ δ (gramP hG β 0)) k
      · obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := hω k le_rfl
        rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
          frobNorm_sq_eq_sum_entries]
        have h1' := frobNorm_sq_eq_sum_entries (gramP hG β (k * δ) ω)
        have h2' := frobNorm_sq_eq_sum_entries (gramComp hG β φ δ (gramP hG β 0) k ω)
        have hn1 : frobNorm (gramP hG β (k * δ) ω) ^ 2 ≤ n ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) h1 2
        have hn2 : frobNorm (gramComp hG β φ δ (gramP hG β 0) k ω) ^ 2 ≤ n ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) h2 2
        calc _ ≤ ∑ i, ∑ j, (2 * gramP hG β (k * δ) ω i j ^ 2 +
              2 * gramComp hG β φ δ (gramP hG β 0) k ω i j ^ 2) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              simp only [Matrix.sub_apply]; nlinarith [sq_nonneg (gramP hG β (k * δ) ω i j +
                gramComp hG β φ δ (gramP hG β 0) k ω i j)]
          _ = 2 * frobNorm (gramP hG β (k * δ) ω) ^ 2 +
              2 * frobNorm (gramComp hG β φ δ (gramP hG β 0) k ω) ^ 2 := by
              rw [h1', h2', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          _ ≤ (2 * n) ^ 2 := by nlinarith
      · rw [Set.indicator_of_notMem hω, gramLaw_frobNorm_zero]; simp; positivity
  have hkδ : (k : ℝ) * δ ≤ T := hNδ ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hk) δ.2
  have e : 2 * d * n ^ 2 * (C₁ * (δ : ℝ)) * k = 2 * d * n ^ 2 * C₁ * (k * δ) := by ring
  have e2 : 2 * (d : ℝ) ^ 2 * n ^ 2 * (C₂ * (δ : ℝ) ^ 2) * k =
      2 * d ^ 2 * n ^ 2 * C₂ * (k * δ) * δ := by ring
  rw [e, e2, mul_right_comm _ (δ : ℝ)]
  have h0 : (0 : ℝ) ≤ δ := δ.2
  gcongr

end MatrixChaos
