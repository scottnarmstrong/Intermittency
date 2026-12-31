module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # The Lindeberg replacement of Proposition `p.clt`, Step 6

`sections/10-clt.tex:108-110`. For a bounded function `G` of `N` increments and a probability
measure `μ`, `llclt3_avg μ G k v` is the expectation of `G` when the increments `l ≥ k` are replaced
by independent variables of law `μ` (the paper's `a_k` before averaging over the first `k`
increments), and the difference of `E G(Δ)` and `E G(Z)` is bounded by the sum of the `N` one-step
differences. -/

public section

open MeasureTheory

namespace LagrangianIntermittency.Invariance

variable {E : Type*} [MeasurableSpace E] {N : ℕ} {μ : Measure E} [IsProbabilityMeasure μ]
  {G : (Fin N → E) → ℝ}

/-- `G` with the increments `l ≥ k` averaged over independent variables of law `μ`. -/
@[expose] noncomputable def llclt3_avg (μ : Measure E) (G : (Fin N → E) → ℝ) (k : ℕ)
    (v : Fin N → E) : ℝ :=
  ∫ z, G (fun i ↦ if (i : ℕ) < k then v i else z i) ∂Measure.pi fun _ : Fin N ↦ μ

private theorem llclt3_measurable_mix (k : ℕ) :
    Measurable fun p : (Fin N → E) × (Fin N → E) ↦
      fun i : Fin N ↦ if (i : ℕ) < k then p.1 i else p.2 i := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  split <;> fun_prop

omit [IsProbabilityMeasure μ] in
/-- The average depends only on the first `k` increments. -/
theorem llclt3_avg_congr {k : ℕ} {v v' : Fin N → E} (h : ∀ i : Fin N, (i : ℕ) < k → v i = v' i) :
    llclt3_avg μ G k v = llclt3_avg μ G k v' := by
  refine integral_congr_ae (ae_of_all _ fun z ↦ congrArg G (funext fun i ↦ ?_))
  split
  · exact h i ‹_›
  · rfl

omit [IsProbabilityMeasure μ] in
/-- With no increment kept, the average is `E G(Z)`. -/
theorem llclt3_avg_zero (v : Fin N → E) :
    llclt3_avg μ G 0 v = ∫ z, G z ∂Measure.pi fun _ : Fin N ↦ μ := by
  simp [llclt3_avg]

/-- With all increments kept, the average is `G`. -/
theorem llclt3_avg_top (v : Fin N → E) : llclt3_avg μ G N v = G v := by
  simp [llclt3_avg]

/-- The averages of a function bounded by one are bounded by one. -/
theorem llclt3_abs_avg_le (h1 : ∀ v, |G v| ≤ 1) (k : ℕ) (v : Fin N → E) :
    |llclt3_avg μ G k v| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (C := 1)
    (μ := Measure.pi fun _ : Fin N ↦ μ)
    (f := fun z ↦ G (fun i ↦ if (i : ℕ) < k then v i else z i)) (ae_of_all _ fun z ↦ h1 _)
  simpa [llclt3_avg] using h

/-- The averages are measurable in the increments. -/
theorem llclt3_measurable_avg (hG : Measurable G) (k : ℕ) : Measurable (llclt3_avg μ G k) :=
  ((hG.comp (llclt3_measurable_mix k)).stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : Fin N ↦ μ)).measurable

private theorem llclt3_integrable_mix (hG : Measurable G) (h1 : ∀ v, |G v| ≤ 1) (k : ℕ)
    (v : Fin N → E) : Integrable (fun z ↦ G (fun i ↦ if (i : ℕ) < k then v i else z i))
      (Measure.pi fun _ : Fin N ↦ μ) :=
  .of_bound (hG.comp ((llclt3_measurable_mix k).comp
    measurable_prodMk_left)).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ h1 _)

/-- Resampling one coordinate of a product measure preserves it. -/
private theorem llclt3_measurePreserving_update (k : Fin N) :
    MeasurePreserving (fun p : E × (Fin N → E) ↦ Function.update p.2 k p.1)
      (μ.prod (Measure.pi fun _ : Fin N ↦ μ)) (Measure.pi fun _ : Fin N ↦ μ) := by
  have hm : Measurable fun p : E × (Fin N → E) ↦ Function.update p.2 k p.1 := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    rcases eq_or_ne i k with rfl | h
    · simpa using measurable_fst
    · simp only [Function.update_of_ne h]
      fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have e : (fun p : E × (Fin N → E) ↦ Function.update p.2 k p.1) ⁻¹' Set.univ.pi s =
      s k ×ˢ Set.univ.pi (Function.update s k Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h k, fun i ↦ ?_⟩
      rcases eq_or_ne i k with rfl | hik
      · simp
      · simpa [hik] using h i
    · rintro ⟨hk, h⟩ i
      rcases eq_or_ne i k with rfl | hik
      · simpa using hk
      · simpa [hik] using h i
  rw [Measure.map_apply hm (.univ_pi hs), e, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ μ (s i)) (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ μ (Function.update s k Set.univ i))
      (Finset.mem_univ k), Function.update_self, measure_univ, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- One step of the replacement: averaging the increment `k` of the `(k+1)`-st average gives the
`k`-th one. -/
theorem llclt3_avg_step (hG : Measurable G) (h1 : ∀ v, |G v| ≤ 1) {k : ℕ} (hk : k < N)
    (v : Fin N → E) :
    llclt3_avg μ G k v = ∫ u, llclt3_avg μ G (k + 1) (Function.update v ⟨k, hk⟩ u) ∂μ := by
  have hmp := llclt3_measurePreserving_update (μ := μ) (⟨k, hk⟩ : Fin N)
  set F : (Fin N → E) → ℝ := fun z ↦ G (fun i ↦ if (i : ℕ) < k then v i else z i) with hF
  have hFm : Measurable F := hG.comp ((llclt3_measurable_mix k).comp measurable_prodMk_left)
  have hFi : Integrable (fun p : E × (Fin N → E) ↦ F (Function.update p.2 ⟨k, hk⟩ p.1))
      (μ.prod (Measure.pi fun _ : Fin N ↦ μ)) :=
    .of_bound (hFm.comp hmp.measurable).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ h1 _)
  calc llclt3_avg μ G k v
      = ∫ z, F z ∂Measure.map (fun p : E × (Fin N → E) ↦ Function.update p.2 ⟨k, hk⟩ p.1)
          (μ.prod (Measure.pi fun _ : Fin N ↦ μ)) := by rw [hmp.map_eq]; rfl
    _ = ∫ p, F (Function.update p.2 ⟨k, hk⟩ p.1) ∂μ.prod (Measure.pi fun _ : Fin N ↦ μ) :=
        integral_map hmp.measurable.aemeasurable hFm.aestronglyMeasurable
    _ = ∫ u, ∫ z, F (Function.update z ⟨k, hk⟩ u) ∂(Measure.pi fun _ : Fin N ↦ μ) ∂μ :=
        integral_prod _ hFi
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun u ↦ integral_congr_ae (ae_of_all _ fun z ↦ ?_))
        refine congrArg G (funext fun i ↦ ?_)
        rcases eq_or_ne i ⟨k, hk⟩ with rfl | h
        · simp
        · have h' : (i : ℕ) ≠ k := fun e ↦ h (Fin.ext e)
          have e : ((i : ℕ) < k + 1) = ((i : ℕ) < k) := propext (by omega)
          simp only [Function.update_of_ne h, e]

/-- A modulus of `G` in each increment passes to the averages. -/
theorem llclt3_avg_lipschitz (hG : Measurable G) (h1 : ∀ v, |G v| ≤ 1) {ρ : E → E → ℝ}
    (hρ : ∀ v j u u', |G (Function.update v j u) - G (Function.update v j u')| ≤ ρ u u')
    {k : ℕ} (v : Fin N → E) {j : Fin N} (hj : (j : ℕ) < k) (u u' : E) :
    |llclt3_avg μ G k (Function.update v j u) - llclt3_avg μ G k (Function.update v j u')| ≤
      ρ u u' := by
  rw [llclt3_avg, llclt3_avg, ← integral_sub (llclt3_integrable_mix hG h1 _ _)
    (llclt3_integrable_mix hG h1 _ _), ← Real.norm_eq_abs]
  have e (z : Fin N → E) (w : E) :
      (fun i : Fin N ↦ if (i : ℕ) < k then Function.update v j w i else z i) =
        Function.update (fun i : Fin N ↦ if (i : ℕ) < k then v i else z i) j w := by
    funext i
    rcases eq_or_ne i j with rfl | h
    · simp [hj]
    · simp only [Function.update_of_ne h]
  refine (norm_integral_le_of_norm_le_const (C := ρ u u') (ae_of_all _ fun z ↦ ?_)).trans_eq
    (by simp)
  rw [e, e, Real.norm_eq_abs]
  exact hρ _ _ _ _

/-- **Telescoping** (`|a_N − a_0| ≤ Σ |a_{k+1} − a_k|`). -/
theorem llclt3_telescope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : Measurable G) (h1 : ∀ v, |G v| ≤ 1) {D : Ω → Fin N → E} (hD : Measurable D) {B : ℝ}
    (hstep : ∀ k < N, |∫ w, (llclt3_avg μ G (k + 1) (D w) - llclt3_avg μ G k (D w)) ∂P| ≤ B) :
    |(∫ w, G (D w) ∂P) - ∫ z, G z ∂Measure.pi fun _ : Fin N ↦ μ| ≤ N * B := by
  set a : ℕ → ℝ := fun k ↦ ∫ w, llclt3_avg μ G k (D w) ∂P with ha
  have hint (k : ℕ) : Integrable (fun w ↦ llclt3_avg μ G k (D w)) P :=
    .of_bound ((llclt3_measurable_avg hG k).comp hD).aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ llclt3_abs_avg_le h1 k _)
  have hN : a N = ∫ w, G (D w) ∂P := by simp only [ha, llclt3_avg_top]
  have h0 : a 0 = ∫ z, G z ∂Measure.pi fun _ : Fin N ↦ μ := by
    simp only [ha, llclt3_avg_zero]
    rw [integral_const, probReal_univ, one_smul]
  rw [← hN, ← h0, ← Finset.sum_range_sub a N]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ B fun k hk ↦ ?_).trans_eq
      (by rw [Finset.card_range, nsmul_eq_mul]))
  rw [ha]
  dsimp only
  rw [← integral_sub (hint _) (hint _)]
  exact hstep k (Finset.mem_range.1 hk)

end LagrangianIntermittency.Invariance
