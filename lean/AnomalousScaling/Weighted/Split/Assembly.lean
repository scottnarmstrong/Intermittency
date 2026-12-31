module

public import AnomalousScaling.Weighted.Defs.Decomposition
import AnomalousScaling.Root.CountBC.Holder

/-! # Finite branch operations for splitting at a child

The branch maps act on selected indices rather than enumerating the possible radii.
The bounds are on the product of a coefficient and its selected profile.
-/

public section

open MeasureTheory
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {Ω Atom : Type*} {m sel out : MeasurableSpace Ω} {μ : @Measure Ω m}
  {cnt : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞} {D aStar : ℕ}

private theorem split_measurableSet_preimage_index [Countable Atom] {J : Ω → PureIndex Atom}
    (hJ : ∀ i, MeasurableSet[sel] {ω | J ω = i}) (A : Set (PureIndex Atom)) :
    MeasurableSet[sel] (J ⁻¹' A) := by
  have : Countable (PureIndex Atom) :=
    Function.Injective.countable (f := fun i : PureIndex Atom ↦ (i.rate, i.factors))
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        rfl
  have h : J ⁻¹' A = ⋃ j ∈ A, {ω | J ω = j} := by
    ext ω
    simp
  rw [h]
  exact .biUnion (Set.to_countable _) fun j _ ↦ hJ j

/-- A fixed map of child indices preserves measurability of each selector fibre. -/
theorem split_measurableSet_map_index [Countable Atom] {J : Ω → PureIndex Atom}
    (hJ : ∀ i, MeasurableSet[sel] {ω | J ω = i})
    (f : PureIndex Atom → PureIndex Atom) (i : PureIndex Atom) :
    MeasurableSet[sel] {ω | f (J ω) = i} :=
  split_measurableSet_preimage_index hJ (f ⁻¹' {i})

/-- The selected profile is measurable as soon as the selector fibres are measurable. -/
theorem split_measurable_profile [Countable Atom] {J : Ω → PureIndex Atom}
    (hJ : ∀ i, MeasurableSet[sel] {ω | J ω = i}) (CX : ℝ) (t : ℕ → ℝ≥0∞) :
    Measurable[sel] fun ω ↦ (J ω).profile CX t := fun s _ ↦
  split_measurableSet_preimage_index hJ ((fun i ↦ i.profile CX t) ⁻¹' s)

/-- Hölder for the product of two nonnegative coefficients at twice the output order. -/
theorem split_eLpNorm_mul_le [@IsProbabilityMeasure Ω m μ]
    {f g : Ω → ℝ≥0∞} (hf : Measurable[m] f) (hg : Measurable[m] g)
    {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun ω ↦ f ω * g ω) (ENNReal.ofReal q) μ ≤
      eLpNorm f (ENNReal.ofReal (2 * q)) μ * eLpNorm g (ENNReal.ofReal (2 * q)) μ := by
  let F : Fin 2 → Ω → ℝ≥0∞ := ![f, g]
  have hF (i : Fin 2) : Measurable[m] (F i) := by
    fin_cases i
    · exact hf
    · exact hg
  have H := @count_chain_eLpNorm_prod_le Ω (Fin 2) m μ inferInstance Finset.univ F
    (fun i _ ↦ hF i) q hq
  simpa only [Fin.prod_univ_two, F, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using H

/-- Finite indexed branch families give the numbered branches of (e.wt.split). -/
theorem exists_childDecomposition_of_fintype {ι : Type*} [Fintype ι] {Y U : Ω → ℝ≥0∞}
    (hU : Measurable[out] U) (C : ι → Ω → ℝ≥0∞) (J : ι → Ω → PureIndex Atom)
    (hC : ∀ i, Measurable[out] (C i))
    (hJ : ∀ i j, MeasurableSet[sel] {ω | J i ω = j})
    (hd : ∀ i ω, (J i ω).factors.length ≤ D) (ha : ∀ i ω, (J i ω).rate ≤ aStar)
    (hY : ∀ᵐ ω ∂μ, Y ω ≤ U ω + ∑ i, C i ω * (J i ω).eval cnt err ω)
    (CX : ℝ) (t : ℕ → ℝ≥0∞) (q : ℝ≥0∞) :
    ∃ E : ChildDecomposition μ sel out cnt err D aStar Y, E.free = U ∧
      (∑ b, eLpNorm (fun ω ↦ E.mult b ω * E.selectedProfile CX t b ω) q μ) =
        ∑ i, eLpNorm (fun ω ↦ C i ω * (J i ω).profile CX t) q μ := by
  classical
  let e := (Fintype.equivFin ι).symm
  let E : ChildDecomposition μ sel out cnt err D aStar Y := {
    branches := Fintype.card ι
    free := U
    mult b := C (e b)
    index b := J (e b)
    measurableSet_index b j := hJ (e b) j
    measurable_free := hU
    measurable_mult b := hC (e b)
    degree_le b := hd (e b)
    rate_le b := ha (e b)
    dominates := by
      filter_upwards [hY] with ω hω
      rw [e.sum_comp (fun i ↦ C i ω * (J i ω).eval cnt err ω)]
      exact hω }
  refine ⟨E, rfl, ?_⟩
  exact e.sum_comp (fun i ↦ eLpNorm (fun ω ↦ C i ω * (J i ω).profile CX t) q μ)

/-- Multiplication by an outside variable preserves selectors. The cost uses Hölder both
for the free term and for each selected branch. -/
theorem exists_childDecomposition_mul_outside [Countable Atom] [@IsProbabilityMeasure Ω m μ]
    {Y Q : Ω → ℝ≥0∞} (E : ChildDecomposition μ sel out cnt err D aStar Y)
    (hsel : sel ≤ m) (hout : out ≤ m) (hQ : Measurable[out] Q)
    (CX : ℝ) (t : ℕ → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    ∃ F : ChildDecomposition μ sel out cnt err D aStar (fun ω ↦ Y ω * Q ω),
      eLpNorm F.free (ENNReal.ofReal q) μ ≤
        eLpNorm E.free (ENNReal.ofReal (2 * q)) μ * eLpNorm Q (ENNReal.ofReal (2 * q)) μ ∧
      (∑ b, eLpNorm (fun ω ↦ F.mult b ω * F.selectedProfile CX t b ω) (ENNReal.ofReal q) μ) ≤
        (∑ b, eLpNorm (fun ω ↦ E.mult b ω * E.selectedProfile CX t b ω)
            (ENNReal.ofReal (2 * q)) μ) * eLpNorm Q (ENNReal.ofReal (2 * q)) μ := by
  let F : ChildDecomposition μ sel out cnt err D aStar (fun ω ↦ Y ω * Q ω) := {
    branches := E.branches
    free ω := E.free ω * Q ω
    mult b ω := E.mult b ω * Q ω
    index := E.index
    measurableSet_index := E.measurableSet_index
    measurable_free := E.measurable_free.mul hQ
    measurable_mult b := (E.measurable_mult b).mul hQ
    degree_le := E.degree_le
    rate_le := E.rate_le
    dominates := by
      filter_upwards [E.dominates] with ω hω
      refine (mul_le_mul' hω le_rfl).trans_eq ?_
      rw [add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun b _ ↦ by ac_rfl }
  refine ⟨F, split_eLpNorm_mul_le (E.measurable_free.mono hout le_rfl) (hQ.mono hout le_rfl) hq, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hM := (E.measurable_mult b).mono hout le_rfl
  have ht := (E.measurable_comp_index b (fun j ↦ j.profile CX t)).mono hsel le_rfl
  have he : (fun ω ↦ F.mult b ω * F.selectedProfile CX t b ω) =
      fun ω ↦ (E.mult b ω * E.selectedProfile CX t b ω) * Q ω :=
    funext fun ω ↦ by dsimp only [F, ChildDecomposition.selectedProfile]; ac_rfl
  rw [he]
  exact split_eLpNorm_mul_le (hM.mul ht) (hQ.mono hout le_rfl) hq

/-- A capped rare multiplier times one selected branch. A branch retaining fewer
than `N` factors uses the expansion of the multiplier. A branch retaining at least
`N` factors absorbs the deterministic cap in its coefficient. -/
theorem exists_childDecomposition_mul_rare [Countable Atom] [@IsProbabilityMeasure Ω m μ]
    {β : Type*} [Fintype β] {R C : Ω → ℝ≥0∞}
    (E : Expansion (m := m) β μ out cnt err R) {N k : ℕ} (hN : 2 * N ≤ D)
    (hE : ∀ b, (E.index b).Admissible N 0)
    (J : Ω → PureIndex Atom) (hJ : ∀ i, MeasurableSet[sel] {ω | J ω = i})
    (hk : ∀ ω, (J ω).factors.length = k) (hkD : k ≤ D) (ha : ∀ ω, (J ω).rate ≤ aStar)
    (hC : Measurable[out] C) (hsel : sel ≤ m) (hout : out ≤ m)
    (CX : ℝ) (t : ℕ → ℝ≥0∞) {q : ℝ} (hq : 0 < q)
    (cap ε P : ℝ≥0∞) (hR : ∀ ω, R ω ≤ cap)
    (hEn : E.norm CX t (ENNReal.ofReal (2 * q)) ≤ ε)
    (hCn : eLpNorm (fun ω ↦ C ω * (J ω).profile CX t) (ENNReal.ofReal (2 * q)) μ ≤ P)
    (hlarge : N ≤ k → cap *
      eLpNorm (fun ω ↦ C ω * (J ω).profile CX t) (ENNReal.ofReal (2 * q)) μ ≤ ε * P) :
    ∃ F : ChildDecomposition μ sel out cnt err D aStar (fun ω ↦ R ω * (C ω * (J ω).eval cnt err ω)),
      F.free = (fun _ ↦ 0) ∧
      (∑ b, eLpNorm (fun ω ↦ F.mult b ω * F.selectedProfile CX t b ω) (ENNReal.ofReal q) μ) ≤ ε * P := by
  classical
  have hCm := hC.mono hout le_rfl
  have hp := (split_measurable_profile hJ CX t).mono hsel le_rfl
  by_cases hNk : N ≤ k
  · have hpt : ∀ᵐ ω ∂μ, R ω * (C ω * (J ω).eval cnt err ω) ≤
        0 + ∑ _ : Unit, (cap * C ω) * (J ω).eval cnt err ω :=
      ae_of_all _ fun ω ↦ by
        simpa only [Fintype.sum_unique, zero_add, mul_assoc] using
          mul_le_mul' (hR ω) (le_rfl : C ω * (J ω).eval cnt err ω ≤ _)
    obtain ⟨F, hF, hcost⟩ := exists_childDecomposition_of_fintype measurable_const
      (fun _ : Unit ↦ fun ω ↦ cap * C ω) (fun _ ↦ J) (fun _ ↦ hC.const_mul cap)
      (fun _ ↦ hJ) (fun _ ω ↦ (hk ω).le.trans hkD) (fun _ ↦ ha) hpt
      CX t (ENNReal.ofReal q)
    refine ⟨F, hF, ?_⟩
    rw [hcost, Fintype.sum_unique]
    simp only [mul_assoc]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := cap)
      (g := fun ω ↦ C ω * (J ω).profile CX t) _ ((hCm.mul hp).const_mul cap).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by simp only [enorm_eq_self]; exact le_rfl)).trans ?_
    exact (mul_le_mul' le_rfl (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal (by linarith only [hq])))).trans (hlarge hNk)
  · let J' (b : β) (ω : Ω) := (J ω).append (E.index b)
    have hpt : ∀ᵐ ω ∂μ, R ω * (C ω * (J ω).eval cnt err ω) ≤
        0 + ∑ b, (C ω * E.coeff b ω) * (J' b ω).eval cnt err ω := by
      filter_upwards [E.dominates] with ω hω
      rw [tsum_fintype] at hω
      refine (mul_le_mul' hω le_rfl).trans_eq ?_
      rw [zero_add, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by
        dsimp only [J']
        rw [PureIndex.eval_append]
        ac_rfl
    have hd' (b : β) (ω : Ω) : (J' b ω).factors.length ≤ D := by
      change ((J ω).factors ++ (E.index b).factors).length ≤ D
      rw [List.length_append, hk]
      have := (hE b).1
      omega
    have ha' (b : β) (ω : Ω) : (J' b ω).rate ≤ aStar := by
      change (J ω).rate + (E.index b).rate ≤ aStar
      rw [Nat.eq_zero_of_le_zero (hE b).2.1, add_zero]
      exact ha ω
    obtain ⟨F, hF, hcost⟩ := exists_childDecomposition_of_fintype measurable_const
      (fun b ω ↦ C ω * E.coeff b ω) J' (fun b ↦ hC.mul (E.measurable_coeff b))
      (fun b ↦ split_measurableSet_map_index hJ (·.append (E.index b))) hd' ha' hpt
      CX t (ENNReal.ofReal q)
    refine ⟨F, hF, ?_⟩
    rw [hcost]
    let B b := (E.index b).profile CX t
    let V := fun ω ↦ C ω * (J ω).profile CX t
    have hbound b : eLpNorm (fun ω ↦ C ω * E.coeff b ω * (J' b ω).profile CX t)
        (ENNReal.ofReal q) μ ≤ B b * (P * eLpNorm (E.coeff b) (ENNReal.ofReal (2 * q)) μ) := by
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := B b) (g := fun ω ↦ V ω * E.coeff b ω) _
        (((hCm.mul ((E.measurable_coeff b).mono hout le_rfl)).mul
          (split_measurable_profile (split_measurableSet_map_index hJ (·.append (E.index b))) CX t
            |>.mono hsel le_rfl)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)).trans ?_
      · simp only [enorm_eq_self]
        calc
          _ ≤ (C ω * E.coeff b ω) * ((J ω).profile CX t * B b) :=
            mul_le_mul' le_rfl (PureIndex.profile_append_le _ _ _ _)
          _ = B b * (V ω * E.coeff b ω) := by dsimp only [V]; ac_rfl
      · exact mul_le_mul' le_rfl ((split_eLpNorm_mul_le (hCm.mul hp)
          ((E.measurable_coeff b).mono hout le_rfl) hq).trans (mul_le_mul' hCn le_rfl))
    refine (Finset.sum_le_sum fun b _ ↦ hbound b).trans ?_
    have hsum : (∑ b, B b * (P * eLpNorm (E.coeff b) (ENNReal.ofReal (2 * q)) μ)) =
        E.norm CX t (ENNReal.ofReal (2 * q)) * P := by
      rw [Expansion.norm, tsum_fintype, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [B]; ac_rfl
    rw [hsum]
    exact mul_le_mul' hEn le_rfl

/-- Combining the ordinary branches with the decompositions of the exceptional terms
adds their branch costs. -/
theorem exists_childDecomposition_add_pieces {α β : Type*} [Fintype α] [Fintype β]
    {Y U : Ω → ℝ≥0∞} (hU : Measurable[out] U)
    (C : α → Ω → ℝ≥0∞) (J : α → Ω → PureIndex Atom)
    (hC : ∀ i, Measurable[out] (C i)) (hJ : ∀ i j, MeasurableSet[sel] {ω | J i ω = j})
    (hd : ∀ i ω, (J i ω).factors.length ≤ D) (ha : ∀ i ω, (J i ω).rate ≤ aStar)
    (Z : β → Ω → ℝ≥0∞) (F : ∀ b, ChildDecomposition μ sel out cnt err D aStar (Z b))
    (hF : ∀ b, (F b).free = (fun _ ↦ 0))
    (hY : ∀ᵐ ω ∂μ, Y ω ≤ U ω + (∑ i, C i ω * (J i ω).eval cnt err ω) + ∑ b, Z b ω)
    (CX : ℝ) (t : ℕ → ℝ≥0∞) (q : ℝ≥0∞) :
    ∃ E : ChildDecomposition μ sel out cnt err D aStar Y, E.free = U ∧
      (∑ b, eLpNorm (fun ω ↦ E.mult b ω * E.selectedProfile CX t b ω) q μ) =
        (∑ i, eLpNorm (fun ω ↦ C i ω * (J i ω).profile CX t) q μ) +
          ∑ b, ∑ j, eLpNorm (fun ω ↦ (F b).mult j ω * (F b).selectedProfile CX t j ω) q μ := by
  classical
  let ι := α ⊕ (Σ b : β, Fin (F b).branches)
  let C' : ι → Ω → ℝ≥0∞ := Sum.elim C (fun b ↦ (F b.1).mult b.2)
  let J' : ι → Ω → PureIndex Atom := Sum.elim J (fun b ↦ (F b.1).index b.2)
  have hc' (i : ι) : Measurable[out] (C' i) := by
    cases i with
    | inl a => exact hC a
    | inr b => exact (F b.1).measurable_mult b.2
  have hj' (i : ι) : ∀ j, MeasurableSet[sel] {ω | J' i ω = j} := by
    cases i with
    | inl a => exact hJ a
    | inr b => exact (F b.1).measurableSet_index b.2
  have hd' (i : ι) : ∀ ω, (J' i ω).factors.length ≤ D := by
    cases i with
    | inl a => exact hd a
    | inr b => exact (F b.1).degree_le b.2
  have ha' (i : ι) : ∀ ω, (J' i ω).rate ≤ aStar := by
    cases i with
    | inl a => exact ha a
    | inr b => exact (F b.1).rate_le b.2
  have hpt : ∀ᵐ ω ∂μ, Y ω ≤ U ω + ∑ i, C' i ω * (J' i ω).eval cnt err ω := by
    filter_upwards [hY, ae_all_iff.2 (fun b ↦ (F b).dominates)] with ω hω hdom
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, ← add_assoc]
    refine hω.trans (add_le_add_right (Finset.sum_le_sum fun b _ ↦ ?_) _)
    simpa only [hF, zero_add, C', J', Sum.elim_inr] using hdom b
  obtain ⟨E, hEf, hcost⟩ := exists_childDecomposition_of_fintype hU C' J' hc' hj' hd' ha' hpt CX t q
  refine ⟨E, hEf, ?_⟩
  rw [hcost, Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl

end AnomalousScaling.Weighted
