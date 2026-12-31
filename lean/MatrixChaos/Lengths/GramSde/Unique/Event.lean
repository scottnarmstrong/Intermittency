module

public import MatrixChaos.Common.Ito.Unique.Ball
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.MeasurableSpace
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! # Localization events for the Gram equation

`gramEvent n R R' s` is the event that `n⁻¹ ≤ R_u, R'_u` (Loewner order) and `|R_u|_F, |R'_u|_F ≤ n`
for all `u ≤ s`.  It plays the role of `{s < τ_n}` for the exit time `τ_n` of
`{n⁻¹ ≤ R ≤ n}` (06:47): it is `𝓕 s`-measurable for continuous adapted `R, R'`, decreases in `s`, and
exhausts `Ω` for continuous positive definite `R, R'`.
-/

public section
open Set Filter Matrix MeasureTheory
open scoped NNReal MatrixOrder

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*}

/-- The box `{A : n⁻¹ ≤ A, |A|_F ≤ n}` (Loewner order). -/
@[expose] def gramBox (n : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {A | n⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A ∧ frobNorm A ≤ n}

/-- The event that `R` and `R'` stay in `gramBox n` up to time `s`. -/
@[expose] def gramEvent (n : ℝ) (R R' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (s : ℝ≥0) : Set Ω :=
  {ω | ∀ u ≤ s, R u ω ∈ gramBox n ∧ R' u ω ∈ gramBox n}

private theorem gramEvent_continuous_frobNorm :
    Continuous (frobNorm : Matrix (Fin d) (Fin d) ℝ → ℝ) := by
  simpa only [Real.rpow_one] using (continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one)

theorem isClosed_gramBox (n : ℝ) : IsClosed (gramBox (d := d) n) :=
  (isClosed_le continuous_const continuous_id).inter
    (isClosed_le gramEvent_continuous_frobNorm continuous_const)

theorem gramEvent_anti {n : ℝ} {R R' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {s t : ℝ≥0} (hst : s ≤ t) :
    gramEvent n R R' t ⊆ gramEvent n R R' s := fun _ hω u hu => hω u (hu.trans hst)

variable {mΩ : MeasurableSpace Ω} {R R' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Adaptedness of the localization event. -/
theorem measurableSet_gramEvent {𝓕 : Filtration ℝ≥0 mΩ}
    (hRa : ∀ t, Measurable[𝓕 t] (R t)) (hR'a : ∀ t, Measurable[𝓕 t] (R' t))
    (hRc : ∀ ω, Continuous fun t => R t ω) (hR'c : ∀ ω, Continuous fun t => R' t ω)
    (n : ℝ) (s : ℝ≥0) : MeasurableSet[𝓕 s] (gramEvent n R R' s) := by
  obtain ⟨S, hSc, hSs, hSd⟩ := exists_countable_closure_Iic s
  have he : gramEvent n R R' s =
      ⋂ u ∈ S, ({ω | R u ω ∈ gramBox n} ∩ {ω | R' u ω ∈ gramBox n}) := by
    ext ω
    simp only [gramEvent, mem_ofPred_eq, mem_iInter, mem_inter_iff]
    refine ⟨fun h u hu => h u (hSs hu), fun h => ?_⟩
    have h1 := forall_mem_of_countable_closure (hRc ω).continuousOn (isClosed_gramBox n) hSs hSd
      fun u hu => (h u hu).1
    have h2 := forall_mem_of_countable_closure (hR'c ω).continuousOn (isClosed_gramBox n) hSs hSd
      fun u hu => (h u hu).2
    exact fun u hu => ⟨h1 u hu, h2 u hu⟩
  rw [he]
  refine MeasurableSet.biInter hSc fun u hu => ?_
  exact ((hRa u).mono (𝓕.mono (hSs hu)) le_rfl (isClosed_gramBox n).measurableSet).inter
    ((hR'a u).mono (𝓕.mono (hSs hu)) le_rfl (isClosed_gramBox n).measurableSet)

/-- A continuous path of positive definite matrices on `[0, t]` is bounded below by `ε·1`. -/
theorem exists_smul_one_le {A : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ} (hc : Continuous A)
    (hp : ∀ u, (A u).PosDef) (t : ℝ≥0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ≤ t, ε • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A u := by
  classical
  let K : Set (Fin d → ℝ) := {v | v ⬝ᵥ v = 1}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := 1)).subset fun v hv => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have : v i ^ 2 ≤ 1 := by
      calc v i ^ 2 ≤ ∑ j, v j * v j := by
            simpa [sq] using Finset.single_le_sum (f := fun j => v j * v j)
              (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
        _ = 1 := hv
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hIic : IsCompact (Iic t) := by
    have : Icc (0 : ℝ≥0) t = Iic t := by ext; simp
    rw [← this]; exact isCompact_Icc
  have key : ∃ m : ℝ, 0 < m ∧ ∀ u ≤ t, ∀ v ∈ K, m ≤ v ⬝ᵥ (A u *ᵥ v) := by
    by_cases hne : K.Nonempty
    · obtain ⟨⟨u₀, v₀⟩, ⟨hu₀, hv₀⟩, hmin⟩ := (hIic.prod hK).exists_isMinOn
        (f := fun p : ℝ≥0 × (Fin d → ℝ) => p.2 ⬝ᵥ (A p.1 *ᵥ p.2)) (Set.Nonempty.prod (⟨(0 : ℝ≥0), mem_Iic.2 zero_le⟩ : (Iic t).Nonempty) hne)
        (by fun_prop)
      refine ⟨v₀ ⬝ᵥ (A u₀ *ᵥ v₀), ?_, fun u hu v hv => hmin (⟨hu, hv⟩ : (u, v) ∈ Iic t ×ˢ K)⟩
      have hv0 : v₀ ≠ 0 := by
        rintro rfl
        simp [K] at hv₀
      simpa using (hp u₀).dotProduct_mulVec_pos hv0
    · exact ⟨1, one_pos, fun u _ v hv => (hne ⟨v, hv⟩).elim⟩
  obtain ⟨m, hm, hmK⟩ := key
  refine ⟨m, hm, fun u hu => Matrix.le_iff.2 (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_)⟩
  · exact (hp u).isHermitian.sub (by simp [IsHermitian])
  · simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    by_cases hx : x = 0
    · simp [hx]
    · have hc : 0 < x ⬝ᵥ x := by
        rcases (dotProduct_self_star_nonneg x).eq_or_lt with h | h
        · exact absurd (dotProduct_star_self_eq_zero.1 (by simpa using h.symm)) hx
        · simpa using h
      set r := (Real.sqrt (x ⬝ᵥ x))⁻¹
      have hr : r * r * (x ⬝ᵥ x) = 1 := by
        simp only [r]; rw [← mul_inv, Real.mul_self_sqrt hc.le]; field_simp
      have := hmK u hu (r • x) (by
        simp only [K, mem_ofPred_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [← hr]; ring)
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
      have h2 : m * (r * r * (x ⬝ᵥ x)) ≤ r * (r * (x ⬝ᵥ A u *ᵥ x)) := by rw [hr]; linarith
      have hrr : 0 < r * r := by
        have : 0 < r := inv_pos.2 (Real.sqrt_pos.2 hc)
        positivity
      nlinarith

private theorem exists_forall_mem_gramBox {A : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ} (hc : Continuous A)
    (hp : ∀ u, (A u).PosDef) (t : ℝ≥0) : ∃ n₀ : ℝ, ∀ n ≥ n₀, ∀ u ≤ t, A u ∈ gramBox n := by
  obtain ⟨ε, hε, hlow⟩ := exists_smul_one_le hc hp t
  have hIic : IsCompact (Iic t) := by
    have : Icc (0 : ℝ≥0) t = Iic t := by ext; simp
    rw [← this]; exact isCompact_Icc
  obtain ⟨C, hC⟩ := hIic.exists_bound_of_continuousOn
    (gramEvent_continuous_frobNorm.comp_continuousOn hc.continuousOn)
  refine ⟨max ε⁻¹ C, fun n hn u hu => ⟨?_, ?_⟩⟩
  · have hn0 : 0 < n := lt_of_lt_of_le (inv_pos.2 hε) ((le_max_left _ _).trans hn)
    refine le_trans ?_ (hlow u hu)
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.2 (by
      rw [inv_le_comm₀ hn0 hε]; exact (le_max_left _ _).trans hn))
  · exact (le_abs_self _).trans ((hC u hu).trans ((le_max_right _ _).trans hn))

/-- Every pair of continuous positive definite paths stays in some `gramBox n` up to time `t`. -/
theorem exists_mem_gramEvent {R R' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hRc : ∀ ω, Continuous fun t => R t ω) (hR'c : ∀ ω, Continuous fun t => R' t ω)
    (hRp : ∀ t ω, (R t ω).PosDef) (hR'p : ∀ t ω, (R' t ω).PosDef) (t : ℝ≥0) (ω : Ω) :
    ∃ m : ℕ, ω ∈ gramEvent ((m : ℝ) + 1) R R' t := by
  obtain ⟨n₁, h₁⟩ := exists_forall_mem_gramBox (hRc ω) (fun u => hRp u ω) t
  obtain ⟨n₂, h₂⟩ := exists_forall_mem_gramBox (hR'c ω) (fun u => hR'p u ω) t
  obtain ⟨m, hm⟩ := exists_nat_ge (max n₁ n₂)
  have hn : max n₁ n₂ ≤ (m : ℝ) + 1 := hm.trans (by linarith)
  exact ⟨m, fun u hu => ⟨h₁ _ ((le_max_left _ _).trans hn) u hu, h₂ _ ((le_max_right _ _).trans hn) u hu⟩⟩

end MatrixChaos
