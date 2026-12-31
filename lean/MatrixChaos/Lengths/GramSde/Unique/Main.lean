module

public import MatrixChaos.Lengths.GramSde.Unique.Local
import MatrixChaos.Common.Ito.Unique.Two
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # Pathwise uniqueness of the Gram equation on `[0, Λ]`

`sections/01-statements.tex:197` (Proposition 2.11), `06-pf-brownian.tex:47`. Let `R, R'` be continuous
adapted `Sym₊₊(d)`-valued solutions of `R_t = 1 + ∫_0^t 2β √R dS √R` (dyadic Itô sums converging in
probability). Localizing at `A_n(s) = {n⁻¹ ≤ R_u, R'_u, |R_u|_F, |R'_u|_F ≤ n, u ≤ s}` the grid sums of the
difference have energy `≤ c_n (t/N) ∑ F(s_k)` (`gramLocal_exists`, isometry and Lipschitz bound of `√·`),
where `F(s) = E|1_{A(s)}(R - R')_s|²`; Fatou and the grid Gronwall lemma give `F = 0`, and `n → ∞` gives
`R = R'`. This is the route of `itoUnique_ae_eq_zero` with the exit time replaced by the events `gramEvent`.
-/

public section
open MeasureTheory ProbabilityTheory Filter Matrix Finset Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {Λ : ℝ≥0} {C₀ : ℝ}
  {S R R' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

open EulerL2 in
/-- **Pathwise uniqueness of the Gram equation on `[0, Λ]`.** -/
theorem gramUnique_ae_eq (hS : IsEulerDriver P Λ C₀ S Sig) (hSa : ∀ t ≤ Λ, Measurable[𝓕 t] (S t))
    (hind : ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ →
      Indep (MeasurableSpace.comap (fun ω => S t ω - S s ω) inferInstance) (𝓕 s) P)
    (β : ℝ) (hRc : ∀ ω, Continuous fun t => R t ω) (hR'c : ∀ ω, Continuous fun t => R' t ω)
    (hRp : ∀ t ω, (R t ω).PosDef) (hR'p : ∀ t ω, (R' t ω).PosDef)
    (hRa : ∀ t, Measurable[𝓕 t] (R t)) (hR'a : ∀ t, Measurable[𝓕 t] (R' t))
    (hR : ∀ t ≤ Λ, ∀ i j, TendstoInMeasure P
      (fun n ω => stochSum 0 S (fun u ω => (2 * β) • CFC.sqrt (R u ω)) (fun u ω => CFC.sqrt (R u ω))
        0 t (2 ^ n) ω i j) atTop (fun ω => (R t ω - 1) i j))
    (hR' : ∀ t ≤ Λ, ∀ i j, TendstoInMeasure P
      (fun n ω => stochSum 0 S (fun u ω => (2 * β) • CFC.sqrt (R' u ω))
        (fun u ω => CFC.sqrt (R' u ω)) 0 t (2 ^ n) ω i j) atTop (fun ω => (R' t ω - 1) i j)) :
    ∀ᵐ ω ∂P, ∀ t ≤ Λ, R t ω = R' t ω := by
  have hP := hS.isProbabilityMeasure
  have hDa (t : ℝ≥0) : Measurable[𝓕 t] (fun ω => R t ω - R' t ω) :=
    euler_measurable_sub (hRa t) (hR'a t)
  have hF : ∀ m : ℕ, ∀ t ≤ Λ, energy P ((gramEvent ((m : ℝ) + 1) R R' t).indicator
      (fun ω => R t ω - R' t ω)) = 0 := by
    intro m
    have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hbound (t : ℝ≥0) (ω : Ω) : frobNorm ((gramEvent ((m : ℝ) + 1) R R' t).indicator
        (fun ω => R t ω - R' t ω) ω) ≤ 2 * ((m : ℝ) + 1) := by
      by_cases hω : ω ∈ gramEvent ((m : ℝ) + 1) R R' t
      · rw [Set.indicator_of_mem hω]
        have h := hω t le_rfl
        exact (gramLocal_frobNorm_sub_le _ _).trans (by linarith [h.1.2, h.2.2])
      · rw [Set.indicator_of_notMem hω]
        have : frobNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by simp [frobNorm, frob_eq_sum_entries]
        simp [this, hn.le]
    have hc : 0 ≤ 4 * (β ^ 2 * d * ((m : ℝ) + 1) ^ 2) * varianceRate d C₀ :=
      mul_nonneg (by positivity) varianceRate_nonneg
    refine itoUnique_gronwall (K := (2 * ((m : ℝ) + 1)) ^ 2) hc (fun t _ => energy_nonneg _)
      (fun t ht => ?_) fun t ht ε hε => ?_
    · rw [energy]
      calc _ ≤ ∫ _ : Ω, (2 * ((m : ℝ) + 1)) ^ 2 ∂P :=
            integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _)
              (.of_forall fun ω => pow_le_pow_left₀ (frobNorm_nonneg _) (hbound t ω) 2)
        _ = _ := by simp
    · have hpi : TendstoInMeasure P
          (fun m ω => Matrix.of.symm
            (stochSum 0 S (fun u ω => (2 * β) • CFC.sqrt (R u ω)) (fun u ω => CFC.sqrt (R u ω))
              0 t (2 ^ m) ω -
             stochSum 0 S (fun u ω => (2 * β) • CFC.sqrt (R' u ω)) (fun u ω => CFC.sqrt (R' u ω))
              0 t (2 ^ m) ω)) atTop
          (fun ω => Matrix.of.symm (R t ω - R' t ω)) := by
        refine tendstoInMeasure_pi (E := fun _ : Fin d => Fin d → ℝ) fun i =>
          tendstoInMeasure_pi (E := fun _ : Fin d => ℝ) fun j => ?_
        have := tendstoInMeasure_sub (hR t ht i j) (hR' t ht i j)
        simp only [Matrix.sub_apply, sub_sub_sub_cancel_right] at this
        exact this
      obtain ⟨ns, hns, hae⟩ := hpi.exists_seq_tendsto_ae
      choose G hG₂ hG hGe using fun k => gramLocal_exists hS hSa hind β hRa hR'a hRc hR'c hn ht
        (N := 2 ^ ns k) (Nat.two_pow_pos _)
      obtain ⟨k, hk⟩ := itoUnique_energy_indicator_le (A := gramEvent ((m : ℝ) + 1) R R' t)
        (X := G) (Y := fun ω => R t ω - R' t ω) (K := 2 * ((m : ℝ) + 1)) hG₂
        ((hDa t).mono (𝓕.le t) le_rfl) (𝓕.le t _ (measurableSet_gramEvent hRa hR'a hRc hR'c _ t))
        (fun ω hω => (gramLocal_frobNorm_sub_le _ _).trans (by linarith [(hω t le_rfl).1.2, (hω t le_rfl).2.2]))
        (by
          filter_upwards [hae] with ω hω hmem
          exact hω.congr fun k => (hGe k ω hmem).symm) hε
      refine ⟨2 ^ ns k, Nat.two_pow_pos _, hk.trans ?_⟩
      have := hG k
      push_cast at this ⊢
      linarith
  have hD0 : ∀ t ≤ Λ, ∀ᵐ ω ∂P, R t ω - R' t ω = 0 := by
    intro t ht
    have hn (m : ℕ) : ∀ᵐ ω ∂P, ω ∈ gramEvent ((m : ℝ) + 1) R R' t → R t ω - R' t ω = 0 := by
      have hY : ∀ i j, MemLp (fun ω => ((gramEvent ((m : ℝ) + 1) R R' t).indicator
          (fun ω => R t ω - R' t ω)) ω i j) 2 P := fun i j => by
        refine MemLp.of_bound ?_ (2 * ((m : ℝ) + 1)) (.of_forall fun ω => ?_)
        · exact (((hDa t).mono (𝓕.le t) le_rfl).indicator
            (𝓕.le t _ (measurableSet_gramEvent hRa hR'a hRc hR'c _ t))).eval_matrix.aestronglyMeasurable
        · rw [Real.norm_eq_abs]
          refine (abs_apply_le_frobNorm _ i j).trans ?_
          by_cases hω : ω ∈ gramEvent ((m : ℝ) + 1) R R' t
          · rw [Set.indicator_of_mem hω]
            exact (gramLocal_frobNorm_sub_le _ _).trans
              (by linarith [(hω t le_rfl).1.2, (hω t le_rfl).2.2])
          · rw [Set.indicator_of_notMem hω]
            have : frobNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
              simp [frobNorm, frob_eq_sum_entries]
            rw [this]; positivity
      have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        (integrable_sq_frobNorm hY)).1 (hF m t ht)
      filter_upwards [h0] with ω hω hmem
      rw [Set.indicator_of_mem hmem] at hω
      have : frobNorm (R t ω - R' t ω) = 0 := pow_eq_zero_iff two_ne_zero |>.1 hω
      exact Matrix.ext fun i j => abs_nonpos_iff.1
        ((abs_apply_le_frobNorm _ i j).trans this.le)
    filter_upwards [ae_all_iff.2 hn] with ω hω
    obtain ⟨m, hmem⟩ := exists_mem_gramEvent hRc hR'c hRp hR'p t ω
    exact hω m hmem
  obtain ⟨T, hTc, hTs, hTd⟩ := exists_countable_closure_Iic Λ
  filter_upwards [(ae_ball_iff hTc).2 fun t ht => hD0 t (hTs ht)] with ω hω t ht
  exact sub_eq_zero.1 (forall_mem_of_countable_closure (C := {0})
    ((hRc ω).sub (hR'c ω)).continuousOn isClosed_singleton hTs hTd hω t ht)

end MatrixChaos
