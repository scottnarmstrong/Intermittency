module

public import MatrixChaos.Lengths.GramSde.Law.Comp.Defs
public import MatrixChaos.Lengths.GramSde.Law.Markov
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Lengths.GramSde.Eq.Orth
import MatrixChaos.Lengths.GramSde.Stilde.Close
import MatrixChaos.Lengths.GramSde.Unique.Sqrt

/-! # The comparator chain and its law

`sections/06-pf-brownian.tex:47`. On the grid `kδ` with the filtration `𝒢_k = 𝓕_{kδ}` (augmented past of the
driver), the comparator chain is `Q_0 = Q0`, `Q_{k+1} = √Q_k R^E_k √Q_k` with `R^E_k = gramCompIncr` the
comparator increment of `Σ_k = Oᵗ ΔS_k O`. The `Σ_k` are independent of `𝒢_k` with the law of `ΔS_k`, which
depends only on `σ_S²` (the symmetrization kills `σ_Ω²`); so by `identDistrib_markovChain` the law of
`(Q_0, …, Q_N)` is the same for `(σ_S², σ_Ω², β)` and `(σ_S², σ_Ω'², β)`, whatever `φ` is.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The grid filtration `𝒢_k = 𝓕_{kδ}`. -/
@[expose] def gramCompGrid (hG : IsSlBrownian P G σS2 σΩ2) (δ : ℝ≥0) (k : ℕ) : MeasurableSpace Ω :=
  augmentedFiltration P G hG.measurable ((k : ℝ≥0) * δ)

/-- The comparator chain `Q_{k+1} = √Q_k R^E_k √Q_k`, started at `Q0`. -/
@[expose] noncomputable def gramComp (hG : IsSlBrownian P G σS2 σΩ2) (β φ : ℝ) (δ : ℝ≥0)
    (Q0 : Ω → Matrix (Fin d) (Fin d) ℝ) : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ
  | 0 => Q0
  | k + 1 => fun ω => CFC.sqrt (gramComp hG β φ δ Q0 k ω) *
      gramCompIncr hG β φ ((k : ℝ≥0) * δ) δ ω * CFC.sqrt (gramComp hG β φ δ Q0 k ω)

omit [IsProbabilityMeasure P] in
theorem gramCompGrid_mono (hG : IsSlBrownian P G σS2 σΩ2) (δ : ℝ≥0) : Monotone (gramCompGrid hG δ) :=
  fun _ _ hjk => (augmentedFiltration P G hG.measurable).mono (by gcongr)

omit [IsProbabilityMeasure P] in
theorem gramCompGrid_le (hG : IsSlBrownian P G σS2 σΩ2) (δ : ℝ≥0) (k : ℕ) : gramCompGrid hG δ k ≤ mΩ :=
  (augmentedFiltration P G hG.measurable).le _

omit [IsProbabilityMeasure P] in
theorem measurable_gramCompGrid_G (hG : IsSlBrownian P G σS2 σΩ2) {δ t : ℝ≥0} {k : ℕ}
    (h : t ≤ (k : ℝ≥0) * δ) : Measurable[gramCompGrid hG δ k] (G t) :=
  Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le t h le_rfl))

theorem measurable_gramRot_gramCompGrid (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (δ : ℝ≥0) (k : ℕ) :
    Measurable[gramCompGrid hG δ (k + 1)] (gramRot hG β ((k : ℝ≥0) * δ) δ) := by
  have hk : ((k + 1 : ℕ) : ℝ≥0) * δ = (k : ℝ≥0) * δ + δ := by push_cast; ring
  have hO : Measurable[gramCompGrid hG δ (k + 1)] fun ω => gramFrameAt hG β ((k : ℝ≥0) * δ) ω :=
    (((measurable_gramFrame _).comp (measurable_leftBrownian_augmentedFiltration hG β _)).mono
      (gramCompGrid_mono hG δ (Nat.le_succ k)) le_rfl)
  have hD : Measurable[gramCompGrid hG δ (k + 1)] (gramDS G ((k : ℝ≥0) * δ) δ) :=
    measurable_gramDS (measurable_gramCompGrid_G hG (by rw [hk]))
      (measurable_gramCompGrid_G hG (by rw [hk]; exact le_self_add))
  exact gram_measurable_mul (gram_measurable_mul (gram_measurable_transpose hO) hD) hO

theorem measurable_gramComp (hG : IsSlBrownian P G σS2 σΩ2) (β φ : ℝ) (δ : ℝ≥0)
    {Q0 : Ω → Matrix (Fin d) (Fin d) ℝ} (hQ0 : Measurable[gramCompGrid hG δ 0] Q0) (k : ℕ) :
    Measurable[gramCompGrid hG δ k] (gramComp hG β φ δ Q0 k) := by
  induction k with
  | zero => exact hQ0
  | succ k ih =>
    have h1 := ih.mono (gramCompGrid_mono hG δ (Nat.le_succ k)) le_rfl
    have h2 := (measurable_gramT β φ).comp (measurable_gramRot_gramCompGrid hG β δ k)
    have hs := gramSqrt_measurable h1
    change Measurable[gramCompGrid hG δ (k + 1)] fun ω => CFC.sqrt (gramComp hG β φ δ Q0 k ω) *
      gramCompIncr hG β φ ((k : ℝ≥0) * δ) δ ω * CFC.sqrt (gramComp hG β φ δ Q0 k ω)
    simp_rw [gramCompIncr_eq]
    exact gram_measurable_mul (gram_measurable_mul hs h2) hs

/-- **The law of the comparator chain depends only on `(σ_S², β, φ)`.** -/
theorem identDistrib_gramComp (hd : 2 ≤ d) {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ} {σΩ2' : ℝ}
    (hG : IsSlBrownian P G σS2 σΩ2) (hG' : IsSlBrownian P' G' σS2 σΩ2') (β φ : ℝ) (δ : ℝ≥0)
    {Q0 : Ω → Matrix (Fin d) (Fin d) ℝ} {Q0' : Ω' → Matrix (Fin d) (Fin d) ℝ}
    (hQ0 : Measurable[gramCompGrid hG δ 0] Q0) (hQ0' : Measurable[gramCompGrid hG' δ 0] Q0')
    (h0 : IdentDistrib Q0 Q0' P P') (N : ℕ) :
    IdentDistrib (fun ω (j : Fin (N + 1)) => gramComp hG β φ δ Q0 j ω)
      (fun ω (j : Fin (N + 1)) => gramComp hG' β φ δ Q0' j ω) P P' := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have hF : ∀ _ : ℕ, Measurable fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      CFC.sqrt p.1 * gramT β φ p.2 * CFC.sqrt p.1 := fun _ =>
    gram_measurable_mul (gram_measurable_mul (gramSqrt_measurable measurable_fst)
      ((measurable_gramT β φ).comp measurable_snd)) (gramSqrt_measurable measurable_fst)
  refine identDistrib_markovChain (gramCompGrid_mono hG δ) (gramCompGrid_le hG δ) (gramCompGrid_mono hG' δ)
    (gramCompGrid_le hG' δ) (ζ := fun k => gramRot hG β ((k : ℝ≥0) * δ) δ)
    (ζ' := fun k => gramRot hG' β ((k : ℝ≥0) * δ) δ) hF (measurable_gramComp hG β φ δ hQ0)
    (measurable_gramComp hG' β φ δ hQ0') (fun k => (gramRot_indep_identDistrib hd hG β _ δ).1)
    (fun k => (gramRot_indep_identDistrib hd hG' β _ δ).1) (fun k => .of_forall fun ω => ?_)
    (fun k => .of_forall fun ω => ?_) h0 (fun k => ?_) N
  · simp [gramComp, gramCompIncr_eq]
  · simp [gramComp, gramCompIncr_eq]
  · exact (gramRot_indep_identDistrib hd hG β _ δ).2.trans
      ((identDistrib_gramDS hG hG' _ _ δ).trans (gramRot_indep_identDistrib hd hG' β _ δ).2.symm)

end MatrixChaos
