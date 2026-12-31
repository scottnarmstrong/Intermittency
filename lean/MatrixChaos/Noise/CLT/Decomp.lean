module

public import MatrixChaos.Noise.CLT.Blocks
public import MatrixChaos.Noise.CLT.Variance
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Noise.Var.FunPairing

/-! # Splitting `⟨Φ, E_t⟩` into the cube contributions and a remainder

`sections/10-pf-noise.tex:40–43` (Step 1 of the proof of Theorem 4.6): with `Φ' = Φ 1_G`,
`G = ⋃ Q'`, one has almost surely
`⟨Φ, E_t⟩ = ⟨Φ - Φ', E_t⟩ + ⟨Φ', E_s⟩ + Σ_Q ⟨Φ 1_{Q'}, E_t - E_s⟩`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- `Ψ` is a measurable matrix field bounded by `F` and supported in the ball `B(0, R)`. -/
@[expose] def IsAdm (R F : ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Measurable Ψ ∧ (∀ x, frobNorm (Ψ x) ≤ F) ∧ ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, Ψ x = 0

omit [IsProbabilityMeasure P] [MeasurableSpace Ω] in
theorem IsAdm.indicator {R F : ℝ} (h : IsAdm R F Φ) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) : IsAdm R F (S.indicator Φ) := by
  refine ⟨h.1.indicator hS, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ S
    · simpa [hx] using h.2.1 x
    · simpa [hx, frobNorm, frob] using (frobNorm_nonneg _).trans (h.2.1 0)
  · by_cases hxS : x ∈ S
    · simpa [hxS] using h.2.2 x hx
    · simp [hxS]

omit [IsProbabilityMeasure P] [MeasurableSpace Ω] in
theorem IsAdm.memLp_entry {R F : ℝ} (h : IsAdm R F Φ) (i j : Fin d) :
    MemLp (fun x => Φ x i j) 2 volume := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using measure_ball_lt_top⟩
  have e : (fun x => Φ x i j) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator fun x => Φ x i j := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
    · simp [hx]
    · simp [hx, h.2.2 x hx]
  rw [e, memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet]
  exact MemLp.of_bound (h.1.eval.eval).aestronglyMeasurable F
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le ((abs_apply_le_frobNorm _ i j).trans (h.2.1 x)))

theorem IsAdm.ae_integrable (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ) (hE' : IsJointVersion hX β E')
    {R F : ℝ} (h : IsAdm R F Φ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Integrable fun x => frob (Φ x) (E' t ω x) :=
  (noiseVar_funPairing hd hk hE' t (fun _ _ => h.1.eval.eval) h.memLp_entry h.2.2).1

omit [IsProbabilityMeasure P] [MeasurableSpace Ω] in
private theorem frob_sum_left {ι : Type*} (T : Finset ι) (Ψ : ι → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (B : Matrix (Fin d) (Fin d) ℝ) :
    frob (∑ a ∈ T, Ψ a x) B = ∑ a ∈ T, frob (Ψ a x) B := by
  simp [frob, Matrix.transpose_sum, Finset.sum_mul, Matrix.trace_sum]

/-- Almost surely `⟨Σ_a Ψ_a, E_t⟩ = Σ_a ⟨Ψ_a, E_t⟩`. -/
theorem funPairing_sum_ae (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ) (hE' : IsJointVersion hX β E')
    {R F : ℝ} {ι : Type*} (T : Finset ι) {Ψ : ι → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ a ∈ T, IsAdm R F (Ψ a)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, funPairing (fun x => ∑ a ∈ T, Ψ a x) (E' t ω) = ∑ a ∈ T, funPairing (Ψ a) (E' t ω) := by
  have : ∀ᵐ ω ∂P, ∀ a ∈ T, Integrable fun x => frob (Ψ a x) (E' t ω x) := by
    refine (Filter.eventually_all_finset T).2 fun a ha => ?_
    exact (h a ha).ae_integrable hX hd hk hE' t
  filter_upwards [this] with ω hω
  simp only [funPairing, frob_sum_left]
  exact integral_finsetSum _ hω

/-- Almost surely `⟨Ψ₁ + Ψ₂, E_t⟩ = ⟨Ψ₁, E_t⟩ + ⟨Ψ₂, E_t⟩`. -/
theorem funPairing_add_ae (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ) (hE' : IsJointVersion hX β E')
    {R F : ℝ} {Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h₁ : IsAdm R F Ψ₁) (h₂ : IsAdm R F Ψ₂) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, funPairing (fun x => Ψ₁ x + Ψ₂ x) (E' t ω) =
      funPairing Ψ₁ (E' t ω) + funPairing Ψ₂ (E' t ω) := by
  filter_upwards [h₁.ae_integrable hX hd hk hE' t, h₂.ae_integrable hX hd hk hE' t] with ω a b
  simp only [funPairing, frob, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  exact integral_add a b

theorem indicator_biUnion_eq_sum {ι : Type*} (T : Finset ι) (Q : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hQ : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (Q a) (Q b)) (x : EuclideanSpace ℝ (Fin d)) :
    (⋃ a ∈ T, Q a).indicator Φ x = ∑ a ∈ T, (Q a).indicator Φ x := by
  by_cases hx : x ∈ ⋃ a ∈ T, Q a
  · obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 hx
    rw [Finset.sum_eq_single_of_mem a ha, Set.indicator_of_mem hx, Set.indicator_of_mem hxa]
    intro b hb hba
    exact Set.indicator_of_notMem (fun hxb => Set.disjoint_left.1 (hQ a ha b hb hba.symm) hxa hxb) _
  · rw [Set.indicator_of_notMem hx, Finset.sum_eq_zero]
    exact fun a ha => Set.indicator_of_notMem (fun h => hx (Set.mem_iUnion₂.2 ⟨a, ha, h⟩)) _

/-- The splitting of `⟨Φ, E_t⟩` for `s ≤ t`. -/
theorem funPairing_decomp_ae (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ) (hE' : IsJointVersion hX β E')
    {R F : ℝ} (h : IsAdm R F Φ) {ι : Type*} (T : Finset ι) (Q : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hQm : ∀ a, MeasurableSet (Q a)) (hQb : ∀ a, Bornology.IsBounded (Q a))
    (hQ : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (Q a) (Q b)) (s t : ℝ≥0) :
    ∀ᵐ ω ∂P, funPairing Φ (E' t ω) =
      funPairing ((⋃ a ∈ T, Q a)ᶜ.indicator Φ) (E' t ω) +
      funPairing ((⋃ a ∈ T, Q a).indicator Φ) (E' s ω) +
      ∑ a ∈ T, blockPairing E' Φ (Q a) s t ω := by
  have hG : MeasurableSet (⋃ a ∈ T, Q a) := T.measurableSet_biUnion fun a _ => hQm a
  have hA (a) : IsAdm R F ((Q a).indicator Φ) := h.indicator (hQm a)
  have hsum (u : ℝ≥0) : ∀ᵐ ω ∂P, funPairing ((⋃ a ∈ T, Q a).indicator Φ) (E' u ω) =
      ∑ a ∈ T, funPairing ((Q a).indicator Φ) (E' u ω) := by
    have := funPairing_sum_ae hX hd hk hE' T (fun a _ => hA a) u
    filter_upwards [this] with ω hω
    rw [← hω]
    congr 1
    funext x
    exact indicator_biUnion_eq_sum T Q hQ x
  have hadd : ∀ᵐ ω ∂P, funPairing Φ (E' t ω) =
      funPairing ((⋃ a ∈ T, Q a)ᶜ.indicator Φ) (E' t ω) +
        funPairing ((⋃ a ∈ T, Q a).indicator Φ) (E' t ω) := by
    filter_upwards [funPairing_add_ae hX hd hk hE' (h.indicator hG.compl) (h.indicator hG) t]
      with ω hω
    rw [← hω]
    congr 1
    funext x
    generalize (⋃ a ∈ T, Q a) = G
    by_cases hx : x ∈ G <;> simp [hx]
  have hbp := ae_all_iff.2 fun a : T =>
    blockPairing_ae_eq hX hd hk hE' h.1 h.2.1 (hQm a) (hQb a) s t
  have hbp' : ∀ᵐ ω ∂P, ∀ a ∈ T, blockPairing E' Φ (Q a) s t ω =
      funPairing ((Q a).indicator Φ) (E' t ω) - funPairing ((Q a).indicator Φ) (E' s ω) := by
    filter_upwards [hbp] with ω hω a ha using hω ⟨a, ha⟩
  filter_upwards [hadd, hsum s, hsum t, hbp'] with ω h1 h2 h3 h4
  rw [h1, h3, h2, Finset.sum_congr rfl h4, Finset.sum_sub_distrib]
  ring

end MatrixChaos.Noise
