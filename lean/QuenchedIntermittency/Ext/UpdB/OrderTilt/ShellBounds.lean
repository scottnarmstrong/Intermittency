module

public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Shells
import AnomalousScaling.Exports.ABKCellP3
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Local
import QuenchedIntermittency.Ext.UpdB.OrderTilt.LogMGF
import QuenchedIntermittency.Ext.UpdB.OrderTilt.TiltBounds

/-! # Independence and moments of the shells under the tilt

Section 11, Step 6b, facts (T1), (T2) and (T3) (`12-order.tex:280–289`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh
open scoped ENNReal Real

namespace QuenchedIntermittency.OrderTilt

variable {d : ℕ}

/-- The `σ`-algebra of the values of a shell on `A`. -/
@[expose] def shellValues (A : Set (Vec d)) : MeasurableSpace (ShellField d) :=
  ⨆ x ∈ A, MeasurableSpace.comap (fun j : ShellField d ↦ j x) inferInstance

theorem shellValues_le (A : Set (Vec d)) : shellValues A ≤ (inferInstance : MeasurableSpace _) :=
  iSup₂_le fun x _ ↦ (ShellField.measurable_eval x).comap_le

theorem measurable_eval_shellValues {A : Set (Vec d)} {x : Vec d} (hx : x ∈ A) :
    Measurable[shellValues A] fun j : ShellField d ↦ j x :=
  measurable_iff_comap_le.2 (le_iSup₂ (f := fun y (_ : y ∈ A) ↦
    MeasurableSpace.comap (fun j : ShellField d ↦ j y) inferInstance) x hx)

/-- Under the model law, the values of the shell `k` on two sets at distance `√d 3^k` are
independent. -/
theorem indep_shellValues (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar) (k : ℤ)
    {A B : Set (Vec d)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, Real.sqrt d * 3 ^ k ≤ vecNorm (x - y)) :
    Indep (shellValues A) (shellValues B) (M.P.toMeasure.map fun ω ↦ ω k) := by
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  let D (x : Vec d) : Vec d := (3 : ℝ) ^ k • x
  have hD : Measurable D := measurable_const_smul _
  let Φ (ω : ℤ → ShellField d) := ShellField.triadicScale M.gamma k (ω 0)
  have hΦ : Measurable Φ := (ShellField.measurable_triadicScale _ _).comp (measurable_pi_apply 0)
  have hlaw : (M.P.toMeasure.map fun ω ↦ ω k) = M.P.toMeasure.map Φ := by
    have h : (M.P.toMeasure.map fun ω ↦ ω k) =
        (M.P.toMeasure.map fun ω ↦ ω 0).map (ShellField.triadicScale M.gamma k) := by
      simpa only [ShellField.shellMarginalLaw, ShellField.zeroShellLaw,
        ProbabilityMeasure.toMeasure_map] using
          congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling k)
    rw [h]
    exact Measure.map_map (ShellField.measurable_triadicScale _ _) (measurable_pi_apply 0)
  have hdist : ∀ x ∈ D ⁻¹' A, ∀ y ∈ D ⁻¹' B, Real.sqrt d ≤ vecNorm (x - y) := fun x hx y hy ↦ by
    have h := hAB _ hx _ hy
    rw [show D x - D y = (3 : ℝ) ^ k • (x - y) from (smul_sub _ _ _).symm,
      Algsuperdiff.Section5.Support.vecNorm_smul, abs_of_pos h3, mul_comm] at h
    exact le_of_mul_le_mul_left h h3
  have hind := hM.2.2 _ _ (hD hA) (hD hB) hdist
  have hpre (S : Set (Vec d)) : (shellValues S).comap Φ ≤ ⨆ x ∈ D ⁻¹' S,
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance := by
    simp only [shellValues, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun x hx ↦ ?_
    have hx' : D (((3 : ℝ) ^ k)⁻¹ • x) = x := smul_inv_smul₀ h3.ne' x
    have hle := le_iSup₂ (f := fun y (_ : y ∈ D ⁻¹' S) ↦
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance)
      (((3 : ℝ) ^ k)⁻¹ • x) (show D _ ∈ S by rwa [hx'])
    refine le_trans ?_ hle
    refine measurable_iff_comap_le.1 ?_
    exact (measurable_const_smul (α := Mat d) ((3 : ℝ) ^ (M.gamma * (k : ℝ)))).comp
      (comap_measurable _)
  rw [hlaw, Indep_iff]
  intro E F hE hF
  have hE' := shellValues_le A _ hE
  have hF' := shellValues_le B _ hF
  rw [Measure.map_apply hΦ (hE'.inter hF'), Measure.map_apply hΦ hE', Measure.map_apply hΦ hF']
  exact (Indep_iff _ _ _).1 hind _ _ (hpre A _ ⟨E, hE, rfl⟩) (hpre B _ ⟨F, hF, rfl⟩)

private theorem measurable_map_iff {α β δ : Type*} (m : MeasurableSpace α) [MeasurableSpace δ]
    (N : α → β) (g : β → δ) : Measurable[m.map N] g ↔ Measurable[m] fun a ↦ g (N a) :=
  ⟨fun h _ hS ↦ h hS, fun h _ hS ↦ h hS⟩

variable [NeZero d]

/-- The strain `X_k` is a function of the shell `k` on the ball `B_k` of radius `3^{k+r}`. -/
theorem measurable_shellStrain_shellValues (cstar γ : ℝ) (r : ℕ) (x₀ : Vec d) (k : ℤ) :
    Measurable[shellValues (euclideanBall x₀ ((3 : ℝ) ^ (k + r)))] (shellStrain cstar γ r x₀ k) := by
  have h3 : (0 : ℝ) < 3 ^ r := by positivity
  have hk : (0 : ℝ) < 3 ^ k := by positivity
  let N := normalizedShell γ k x₀
  have hm := measurable_oneShellMatrix_of_values (isDomain_oneShellBall (0 : Vec d) h3)
    (center_mem_euclideanBall 0 h3) 0 0
    ((shellValues (euclideanBall x₀ ((3 : ℝ) ^ (k + r)))).map N) fun y hy ↦ by
      have hy' : x₀ + (3 : ℝ) ^ k • y ∈ euclideanBall x₀ ((3 : ℝ) ^ (k + r)) := by
        have h1 : vecNormSq (y - 0) < (3 ^ r) ^ 2 := hy
        change vecNormSq (x₀ + (3 : ℝ) ^ k • y - x₀) < _
        rw [sub_zero] at h1
        rw [add_sub_cancel_left, vecNormSq_smul, zpow_add₀ (by norm_num), zpow_natCast, mul_pow]
        exact mul_lt_mul_of_pos_left h1 (by positivity)
      have h2 : Measurable[shellValues (euclideanBall x₀ ((3 : ℝ) ^ (k + r)))]
          fun j : ShellField d ↦ N j y := by
        simp only [N, normalizedShell_apply]
        exact (measurable_const_smul (α := Mat d) _).comp (measurable_eval_shellValues hy')
      exact (measurable_map_iff _ N fun j : ShellField d ↦ j y).2 h2
  have h4 : Measurable[shellValues (euclideanBall x₀ ((3 : ℝ) ^ (k + r)))]
      fun j ↦ oneShellMatrix (isDomain_oneShellBall (0 : Vec d) h3) (N j) 0 0 0 :=
    (measurable_map_iff _ N _).1 hm
  unfold shellStrain truncatedStrain oneShellBallSeq
  exact h4.const_mul _

/-- (T1) Let `k ∈ I` and let `A` be at distance `√d 3^k` from `B ∪ B_k`. Under the tilted law the
restriction of the shell `k` to `A` keeps its law and is independent of its restriction to `B`. -/
theorem shellTilt_local (cstar : ℝ) (hcstar : 0 < cstar) (M : ABKModel d) {γ : ℝ}
    (hM : IsShellModel M γ cstar) (r : ℕ) (x₀ : Vec d) (I : Finset ℤ) (K : ℝ) {k : ℤ} (hk : k ∈ I)
    {A B : Set (Vec d)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : ∀ x ∈ A, ∀ y ∈ B ∪ euclideanBall x₀ ((3 : ℝ) ^ (k + r)),
      Real.sqrt d * 3 ^ k ≤ vecNorm (x - y)) :
    let Q := (shellTilt M cstar r x₀ I K).map fun ω ↦ ω k
    (∀ E, MeasurableSet[shellValues A] E → Q E = (M.P.toMeasure.map fun ω ↦ ω k) E) ∧
      Indep (shellValues A) (shellValues B) Q := by
  intro Q
  have hball : MeasurableSet (euclideanBall x₀ ((3 : ℝ) ^ (k + r))) :=
    (isDomain_oneShellBall x₀ (by positivity)).1.measurableSet
  have hQ : Q = _ := (shellTilt_spec cstar hcstar M hM r x₀ I K).2.2.1 k hk
  have hmono {S S' : Set (Vec d)} (h : S ⊆ S') : shellValues S ≤ shellValues S' :=
    biSup_mono h
  have hφ : Measurable[shellValues (B ∪ euclideanBall x₀ ((3 : ℝ) ^ (k + r)))]
      fun j ↦ K * shellStrain cstar M.gamma r x₀ k j :=
    ((measurable_shellStrain_shellValues cstar M.gamma r x₀ k).mono
      (hmono Set.subset_union_right) le_rfl).const_mul K
  obtain ⟨b, hb, h⟩ := exists_shellStrain_law d cstar hcstar
  have hprob : IsProbabilityMeasure (M.P.toMeasure.map fun ω : ℤ → ShellField d ↦ ω k) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).2 inferInstance
  have hint := integrable_exp_mul_of_psi2Norm
    (measurable_shellStrain cstar M.gamma r x₀ k).aemeasurable hb.le (h M γ hM r x₀ k).1 K
  obtain ⟨h₁, h₂⟩ := tilted_of_indep (shellValues_le A) (shellValues_le _)
    (indep_shellValues M hM k hA (hB.union hball) hAB) hφ hint
  rw [hQ]
  exact ⟨h₁, indep_of_indep_of_le_right h₂ (hmono Set.subset_union_left)⟩

/-- (T2), (T3) Let `k ∈ I` and `c = exp (2 b² K²)`, with `b` depending only on `d` and `c*`. For events
and nonnegative variables of the shell `k`, `P_K[E] ≤ c P[E]^{1/2}` and `E_K Z ≤ c (E Z²)^{1/2}`. If
`Z` has values in a normed space and `E exp (|Z|²/τ²) ≤ 2`, then
`E_K exp (|Z - E_K Z|²/(32 c τ²)) ≤ 2`. -/
theorem exists_shellTilt_bounds (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ b : ℝ, 0 < b ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar →
      ∀ (r : ℕ) (x₀ : Vec d) (I : Finset ℤ) (K : ℝ), ∀ k ∈ I,
      let Q := shellTilt M cstar r x₀ I K
      let c := Real.exp (2 * b ^ 2 * K ^ 2)
      (∀ E : Set (ShellField d), MeasurableSet E →
        Q.real {ω | ω k ∈ E} ≤ c * Real.sqrt (M.P.toMeasure.real {ω | ω k ∈ E})) ∧
      (∀ Z : ShellField d → ℝ, Measurable Z → (∀ j, 0 ≤ Z j) →
        MemLp (fun ω : ℤ → ShellField d ↦ Z (ω k)) 2 M.P.toMeasure →
        Integrable (fun ω : ℤ → ShellField d ↦ Z (ω k)) Q ∧
          ∫ ω, Z (ω k) ∂Q ≤ c * Real.sqrt (∫ ω, Z (ω k) ^ 2 ∂M.P.toMeasure)) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : ShellField d → E) (τ : ℝ),
        StronglyMeasurable Z → 0 < τ →
        Integrable (fun ω : ℤ → ShellField d ↦ Real.exp (‖Z (ω k)‖ ^ 2 / τ ^ 2)) M.P.toMeasure →
        ∫ ω, Real.exp (‖Z (ω k)‖ ^ 2 / τ ^ 2) ∂M.P.toMeasure ≤ 2 →
        Integrable (fun ω : ℤ → ShellField d ↦ Z (ω k)) Q ∧
        Integrable (fun ω : ℤ → ShellField d ↦
          Real.exp (‖Z (ω k) - ∫ ω, Z (ω k) ∂Q‖ ^ 2 / (Real.sqrt (32 * c) * τ) ^ 2)) Q ∧
        ∫ ω, Real.exp (‖Z (ω k) - ∫ ω, Z (ω k) ∂Q‖ ^ 2 / (Real.sqrt (32 * c) * τ) ^ 2) ∂Q ≤ 2 := by
  obtain ⟨b, hb, h⟩ := exists_shellStrain_law d cstar hcstar
  refine ⟨b, hb, fun M γ hM r x₀ I K k hk ↦ ?_⟩
  intro Q c
  have hp : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have hprob : IsProbabilityMeasure (M.P.toMeasure.map fun ω : ℤ → ShellField d ↦ ω k) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  obtain ⟨hψ, hs, -⟩ := h M γ hM r x₀ k
  have hQ : Q.map (fun ω ↦ ω k) = _ := (shellTilt_spec cstar hcstar M hM r x₀ I K).2.2.1 k hk
  refine ⟨fun E hE ↦ ?_, fun Z hZ hZ0 hZ2 ↦ ?_, fun E _ _ Z τ hZ hτ hi hi2 ↦ ?_⟩
  · have h1 := measureReal_tilted_le_sqrt hs hb hψ K hE
    rwa [← hQ, map_measureReal_apply hp hE, map_measureReal_apply hp hE] at h1
  · have hZ' : MemLp Z 2 (M.P.toMeasure.map fun ω ↦ ω k) :=
      (memLp_map_measure_iff hZ.aestronglyMeasurable hp.aemeasurable).2 hZ2
    obtain ⟨h1, h2⟩ := integral_tilted_le_sqrt hs hb hψ K hZ' hZ0
    rw [← hQ] at h1 h2
    rw [integral_map hp.aemeasurable hZ.aestronglyMeasurable,
      integral_map hp.aemeasurable (hZ.pow_const 2).aestronglyMeasurable] at h2
    exact ⟨h1.comp_measurable hp, h2⟩
  · have hm : StronglyMeasurable fun j ↦ Real.exp (‖Z j‖ ^ 2 / τ ^ 2) :=
      (by fun_prop : Continuous fun z : E ↦ Real.exp (‖z‖ ^ 2 / τ ^ 2)).comp_stronglyMeasurable hZ
    have hi' := (integrable_map_measure hm.aestronglyMeasurable hp.aemeasurable).2 hi
    have hi2' := (integral_map hp.aemeasurable hm.aestronglyMeasurable).trans_le hi2
    obtain ⟨h1, h2, h3⟩ := integral_exp_sq_sub_mean_tilted_le hs hb hψ K hZ.aestronglyMeasurable
      hτ hi' hi2'
    rw [← hQ] at h1 h2 h3
    rw [integral_map hp.aemeasurable hZ.aestronglyMeasurable] at h2 h3
    refine ⟨h1.comp_measurable hp, h2.comp_measurable hp, ?_⟩
    rwa [integral_map hp.aemeasurable] at h3
    exact ((by fun_prop : Continuous fun z : E ↦ Real.exp (‖z - ∫ ω, Z (ω k) ∂Q‖ ^ 2 /
      (Real.sqrt (32 * c) * τ) ^ 2)).comp_stronglyMeasurable hZ).aestronglyMeasurable

end QuenchedIntermittency.OrderTilt
