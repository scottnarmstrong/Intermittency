module

public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorC
import MatrixChaos.Lengths.GramSde.StildeCont.Specialize
import MatrixChaos.Lengths.GramSde.StildeCont.PolarCont
import MatrixChaos.Lengths.GramSde.Eq.Limit
import MatrixChaos.Lengths.GramSde.Eq.ProductRule
import MatrixChaos.Lengths.GramSde.Eq.Orth
import MatrixChaos.Lengths.GramSde.Stilde.Close
import MatrixChaos.Lengths.GramSde.Unique.Sqrt
import MatrixChaos.Lengths.GramSde.Eq2.Assoc
import MatrixChaos.Lengths.GramSde.Eq2.Driver
import MatrixChaos.Lengths.GramSde.Eq2.Local
import MatrixChaos.Lengths.GramSde.Eq2.Grid
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! Proof of `MatrixChaos.exists_gramEquation_leftBrownian` (`sections/06-pf-brownian.tex:47`,
`sections/01-statements.tex:194-199`). The Brownian motion `S̃ = ∫ Oᵗ dS O` of `gram_exists_brownian_gram`, with
`O = gramPolar 𝐇`, has the sums `∑ 2β P_j^{1/2} ΔS̃_j P_j^{1/2}` which, on the events where `P^{1/2}` is bounded by
`K`, differ from the product-rule sums `∑ 2β e^{-κ s_j} 𝐇_jᵗ ΔS_j 𝐇_j` by a term tending to `0` in `L²` (associativity
of the sums, `gram2_assoc`, for the truncation `P^{1/2} 1_{|P^{1/2}| ≤ K}`); `O P^{1/2} = e^{-κt/2} 𝐇` identifies the
two sums. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos.Provider

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

theorem exists_gramEquation_leftBrownian (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hG : IsSlBrownian P G σS2 σΩ2) {β : ℝ} (_hβ : β ≠ 0)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β)) :
    ∃ S : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, IsSlBrownian P S σS2 0 ∧ (∀ t ω, (S t ω)ᵀ = S t ω) ∧
      (∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t] (S t)) ∧
      (∀ t, Indep (⨆ s, MeasurableSpace.comap (fun ω => S (t + s) ω - S t ω) inferInstance)
        (augmentedFiltration P G hG.measurable t) P) ∧
      ∀ t i j, TendstoInMeasure P
        (fun n ω => stochSum 0 S
          (fun u ω => (2 * β) • CFC.sqrt (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u)) • ((Y u ω)ᵀ * Y u ω)))
          (fun u ω => CFC.sqrt (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u)) • ((Y u ω)ᵀ * Y u ω)))
          0 t (2 ^ n) ω i j) atTop
        (fun ω => (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω) - 1) i j) := by
  obtain ⟨T, hT1, hT2, hT3, hT4, hT5, hOc, hOR⟩ := MatrixChaos.gram_exists_brownian_gram hd hG hY
  refine ⟨T, hT1, hT2, hT3, hT4, fun t i j => ?_⟩
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  set 𝓕 := augmentedFiltration P G hG.measurable with h𝓕
  set R : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun u ω =>
    CFC.sqrt (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u)) • ((Y u ω)ᵀ * Y u ω)) with hRdef
  set O : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun u ω => gramPolar (Y u ω) with hOdef
  have hRs (u : ℝ≥0) (ω : Ω) : (R u ω)ᵀ = R u ω := by
    have h := (CFC.sqrt_nonneg (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u)) • ((Y u ω)ᵀ * Y u ω))).isSelfAdjoint
    rwa [IsSelfAdjoint, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hRa (u : ℝ≥0) : Measurable[𝓕 u] (R u) :=
    gramSqrt_measurable ((gram_measurable_mul (gram_measurable_transpose
      (gram_adapted_version hG β hY u)) (gram_adapted_version hG β hY u)).const_smul
        (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u))))
  have hRm (u : ℝ≥0) : Measurable (R u) := (hRa u).mono (𝓕.le u) le_rfl
  have hOrth (u : ℝ≥0) (ω : Ω) : (O u ω)ᵀ * O u ω = 1 := gramPolar_orth _
  have hOa (u : ℝ≥0) : Measurable[𝓕 u] (O u) := gramPolar_measurable (gram_adapted_version hG β hY u)
  -- the truncated multipliers
  set AK : ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun K u ω =>
    if frobNorm (R u ω) ≤ K then R u ω else 0 with hAK
  have hAb (K : ℕ) (u : ℝ≥0) (ω : Ω) : frobNorm (AK K u ω) ≤ K := by
    simp only [hAK]
    split_ifs with h
    · exact h
    · simp [frobNorm, frob]
  have hAa (K : ℕ) (u : ℝ≥0) : Measurable[𝓕 u] (AK K u) :=
    Measurable.ite ((gram_measurable_frobNorm.comp (hRa u)) measurableSet_Iic) (hRa u) measurable_const
  -- the events where `R` is bounded on the dyadic grids of `[0, t]`
  set E : ℕ → Set Ω := fun K => ⋂ n : ℕ, ⋂ j : ℕ, ⋂ (_ : j < 2 ^ n),
    {ω | frobNorm (R (gramUnif 0 t (2 ^ n) j) ω) ≤ K} with hE
  have hEm (K : ℕ) : MeasurableSet (E K) :=
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (gram_measurable_frobNorm.comp (hRm _)) measurableSet_Iic
  have hEmono : Antitone fun K => (E K)ᶜ := fun K K' h => by
    refine Set.compl_subset_compl.2 fun ω hω => ?_
    simp only [hE, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
    exact fun n j hj => (hω n j hj).trans (Nat.cast_le.2 h)
  -- almost surely
  have hgood : ∀ᵐ ω ∂P, (∀ u, O u ω * R u ω = Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u) / 2) • Y u ω) ∧
      Continuous fun u : ℝ≥0 => O u ω := by
    filter_upwards [hOR, hOc] with ω h1 h2 using ⟨h1, h2⟩
  have hcover : ∀ ω, (∀ u, O u ω * R u ω = Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u) / 2) • Y u ω) →
      Continuous (fun u : ℝ≥0 => O u ω) → ∃ K : ℕ, ω ∈ E K := by
    intro ω h1 h2
    have hRO (u : ℝ≥0) : R u ω = Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u) / 2) •
        ((O u ω)ᵀ * Y u ω) := by
      have := congrArg (fun M => (O u ω)ᵀ * M) (h1 u)
      simp only [← Matrix.mul_assoc, hOrth, Matrix.one_mul, Matrix.mul_smul] at this
      rw [this]
    have hc : Continuous fun u : ℝ≥0 => R u ω := by
      have : (fun u : ℝ≥0 => R u ω) = fun u : ℝ≥0 => Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u) / 2) •
          ((O u ω)ᵀ * Y u ω) := funext hRO
      rw [this]
      exact (by fun_prop : Continuous fun u : ℝ≥0 => Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u) / 2)).smul
        (h2.matrix_transpose.matrix_mul (hY.2.1 ω))
    obtain ⟨K, hK⟩ := gram2_exists_bound hc t
    refine ⟨K, ?_⟩
    simp only [hE, Set.mem_iInter, Set.mem_ofPred_eq]
    intro n j hj
    refine hK _ ((gramUnif_mono (2 ^ n) hj.le).trans (gramUnif_last zero_le (Nat.two_pow_pos n)).le)
  have hEt : Tendsto (fun K : ℕ => P (E K)ᶜ) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) (s := fun K : ℕ => (E K)ᶜ)
      (fun K => (hEm K).compl.nullMeasurableSet) hEmono ⟨0, measure_ne_top _ _⟩
    have h0 : P (⋂ K : ℕ, (E K)ᶜ) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hgood)
      simp only [Set.mem_iInter, Set.mem_compl_iff] at hω
      rintro ⟨h1, h2⟩
      obtain ⟨K, hK⟩ := hcover ω h1 h2
      exact hω K hK
    rwa [h0] at h
  -- the product-rule sums
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  have hPn := gram_productRule hd hS.le hΩ hne hG β hY t
  have hb := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hPn.2 i j)
  -- the associativity, for the truncations
  have hB := fun Λ => gram2_sym_driver hG Λ
  have ha (K : ℕ) := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    ((gram2_assoc (O := O) (A := AK K) (b := 2 * β) hB (gram2_sym_adapted hG)
      (fun s t hst => gram2_sym_indep hG hst) hOrth hOa hOc hT1.measurable hT5
      (Nat.cast_nonneg K) (hAb K) (hAa K) t).2 i j)
  refine gram2_tendstoInMeasure_local (E := E) hEt ha hb fun K n => ?_
  filter_upwards [hgood] with ω hω hωE
  obtain ⟨h1, -⟩ := hω
  have hgrid (j : ℕ) (hj : j < 2 ^ n) :
      AK K (gramUnif 0 t (2 ^ n) j) ω = R (gramUnif 0 t (2 ^ n) j) ω := by
    have : frobNorm (R (gramUnif 0 t (2 ^ n) j) ω) ≤ K := by
      simp only [hE, Set.mem_iInter, Set.mem_ofPred_eq] at hωE
      exact hωE n j hj
    simp [hAK, this]
  have e1 : stochSum 0 T (fun u ω => (2 * β) • R u ω) R 0 t (2 ^ n) ω =
      stochSum 0 T (fun u ω => (2 * β) • AK K u ω) (AK K) 0 t (2 ^ n) ω :=
    gram2_stochSum_congr 0 t (2 ^ n) ω fun j hj => by simp only [hgrid j hj, and_self]
  have e2 : stochSum 0 (gramSym G) (fun u ω => (2 * β) • (R u ω * (O u ω)ᵀ))
      (fun u ω => O u ω * R u ω) 0 t (2 ^ n) ω =
      stochSum 0 (gramSym G) (fun u ω => (2 * β) • (AK K u ω * (O u ω)ᵀ))
        (fun u ω => O u ω * AK K u ω) 0 t (2 ^ n) ω :=
    gram2_stochSum_congr 0 t (2 ^ n) ω fun j hj => by simp only [hgrid j hj, and_self]
  have e3 := gram2_stochSum_polar (S := gramSym G) (O := O) (R := R) (Y := Y)
    (w := fun u => Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u) / 2))
    (e := fun u => Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u))) (2 * β) t (2 ^ n) ω
    (fun u => by rw [← Real.exp_add]; congr 1; ring) h1 (fun u => hRs u ω)
  change (stochSum 0 T (fun u ω => (2 * β) • R u ω) R 0 t (2 ^ n) ω) i j = _
  rw [e1]
  simp only [Matrix.sub_apply, ← e2, e3]
  ring

end MatrixChaos.Provider
