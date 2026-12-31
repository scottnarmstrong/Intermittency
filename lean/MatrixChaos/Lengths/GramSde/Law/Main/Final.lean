module

public import MatrixChaos.Lengths.GramSde.Law.Main.Limit
import MatrixChaos.Common.Law.Distribution
import MatrixChaos.Triadic.Mart.Mean

/-! # The finite-dimensional laws of the Gram process do not depend on `σ_Ω²`

`sections/06-pf-brownian.tex:47`. For times `t_i ≤ T` and the meshes `δ = T/N`, the comparator
chains `Q^N` of the two drivers have the same law (`identDistrib_gramComp`: same `σ_S²`, same `β`,
same `φ`), `Q^N_{⌊t_i/δ⌋} → P_{t_i}` in probability on each side (`tendstoInMeasure_gramComp`), and
laws pass to limits in probability (`IdentDistrib.of_tendstoInMeasure`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 σΩ2' : ℝ}

/-- **The law of `(P_{t_i})_i` depends on `(σ_S², σ_Ω², β)` only through `(σ_S², β)`.** -/
theorem identDistrib_gramP_fdd (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hΩ' : 0 ≤ σΩ2')
    (hG : IsSlBrownian P G σS2 σΩ2) (hG' : IsSlBrownian P' G' σS2 σΩ2') (β : ℝ) {m : ℕ}
    (t : Fin m → ℝ≥0) :
    IdentDistrib (fun ω i => gramP hG β (t i) ω) (fun ω i => gramP hG' β (t i) ω) P P' := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  set T : ℝ≥0 := Finset.univ.sup t + 1 with hTdef
  have hT : 0 < T := by positivity
  have htT : ∀ i, t i ≤ T := fun i => (Finset.le_sup (f := t) (Finset.mem_univ i)).trans le_self_add
  have hk : ∀ (i : Fin m) (N : ℕ), ⌊t i / (T / N)⌋₊ ≤ N := fun i N => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ (div_pos hT (by exact_mod_cast hN))]
      calc t i ≤ T := htT i
        _ = N * (T / N) := by field_simp
  have hφ : ∀ δ : ℝ≥0, gramPhi β P (gramDS G 0 δ) = gramPhi β P' (gramDS G' 0 δ) := fun δ => by
    have hc : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => (NormedSpace.exp ((2 * β) • A)).trace :=
      continuous_finsetSum _ fun i _ => by
        have := Triadic.continuous_matrixExp (d := d)
        fun_prop
    unfold gramPhi
    congr 1
    exact ((identDistrib_gramDS hG hG' 0 0 δ).comp hc.measurable).integral_eq
  have h0 : IdentDistrib (gramP hG β 0) (gramP hG' β 0) P P' :=
    ((IdentDistrib.of_ae_eq (((measurable_gramP_augmentedFiltration hG β le_rfl).mono
      ((augmentedFiltration P G hG.measurable).le _) le_rfl).aemeasurable) (gramP_zero_ae hG β)).trans
      (⟨aemeasurable_const, aemeasurable_const, by simp⟩ :
        IdentDistrib (fun _ : Ω => (1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ : Ω' => 1) P P')).trans
      (IdentDistrib.of_ae_eq aemeasurable_const (gramP_zero_ae hG' β).symm)
  refine IdentDistrib.of_tendstoInMeasure (E := Fin m → Fin d → Fin d → ℝ)
    (X := fun (N : ℕ) ω i => Matrix.of.symm (gramComp hG β (gramPhi β P (gramDS G 0 (T / N)))
      (T / N) (gramP hG β 0) ⌊t i / (T / N)⌋₊ ω))
    (Y := fun (N : ℕ) ω i => Matrix.of.symm (gramComp hG' β (gramPhi β P' (gramDS G' 0 (T / N)))
      (T / N) (gramP hG' β 0) ⌊t i / (T / N)⌋₊ ω)) (fun N => ?_)
    (tendstoInMeasure_pi fun i => tendstoInMeasure_gramComp hd hS hΩ hG β hT (htT i))
    (tendstoInMeasure_pi fun i => tendstoInMeasure_gramComp hd hS hΩ' hG' β hT (htT i))
    (.of_eval fun i => ?_) (.of_eval fun i => ?_)
  · have hm : Measurable fun v : Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ =>
        fun i : Fin m => Matrix.of.symm (v ⟨⌊t i / (T / N)⌋₊, Nat.lt_succ_of_le (hk i N)⟩) :=
      Measurable.of_eval fun i => Measurable.of_eval fun a => Measurable.of_eval fun b =>
        (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (measurable_pi_apply _))
    rw [← hφ]
    have hQ := identDistrib_gramComp hd hG hG' β (gramPhi β P (gramDS G 0 (T / N))) (T / N)
      (measurable_gramP_augmentedFiltration hG β (by simp))
      (measurable_gramP_augmentedFiltration hG' β (by simp)) h0 N
    exact hQ.comp hm
  · exact ((measurable_gramP_augmentedFiltration hG β le_rfl).mono
      ((augmentedFiltration P G hG.measurable).le _) le_rfl).aemeasurable
  · exact ((measurable_gramP_augmentedFiltration hG' β le_rfl).mono
      ((augmentedFiltration P' G' hG'.measurable).le _) le_rfl).aemeasurable

end MatrixChaos
