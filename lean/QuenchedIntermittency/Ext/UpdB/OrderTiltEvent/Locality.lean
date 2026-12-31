module

public import AnomalousScaling.Frozen.Defs.completion
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.ShellBounds
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Prelim.Pullback.Independence
import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
import QuenchedIntermittency.Separation.Background.Errors.Indep

/-! # Locality of the shells under the tilted law

Section 11, Step 6b, fact (T1), joined over the shells (`12-order.tex:280–285, 303–304`). Let the
shell `k` be observed on `A k` by one `σ`-algebra and on `B k` by another, at distance `√d 3^k`, and
let one of the two sets be at that distance from the ball `B_k` of the tilt when `k ∈ I`. Then the
two `σ`-algebras are independent under the tilted law, and so are their completions by the null sets
of the model law. An observation reads only the tilts of the shells `k` for which `A k` is close to
`B_k`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency.OrderTilt
open scoped ENNReal

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ}

theorem shellValues_mono {A B : Set (Vec d)} (h : A ⊆ B) : shellValues A ≤ shellValues B :=
  biSup_mono h

/-- The integral tests on a measurable set are functions of the values on this set. -/
theorem lihLocalSigma_le_shellValues {U : Set (Vec d)} (hU : MeasurableSet U) :
    ShellField.lihLocalSigma U ≤ shellValues U := by
  refine MeasurableSpace.comap_le_iff_le_map.2 (MeasurableSpace.generateFrom_le ?_)
  rintro _ ⟨i, k, ψ, hψ, hs, t, ht, rfl⟩
  have h : Measurable[shellValues U]
      fun j : ShellField d ↦ entryTestR i k ψ (ShellField.forgetShell j) := by
    let : MeasurableSpace (ShellField d) := shellValues U
    have h1 : Measurable (Function.uncurry fun (x : U) (j : ShellField d) ↦ j x.1 i k) := by
      refine measurable_uncurry_of_continuous_of_measurable (fun j ↦ ?_) fun x ↦ ?_
      · have hj : Continuous fun x : Vec d ↦ j x := j.1.1.continuous
        exact ((continuous_apply k).comp ((continuous_apply i).comp hj)).comp continuous_subtype_val
      · exact (measurable_pi_apply k).comp ((measurable_pi_apply i).comp
          (measurable_eval_shellValues x.2))
    have h2 : Measurable fun q : ShellField d × U ↦ q.1 q.2.1 i k * ψ q.2.1 :=
      (h1.comp measurable_swap).mul
        (hψ.measurable.comp (measurable_subtype_coe.comp measurable_snd))
    have : SigmaFinite (Measure.comap ((↑) : U → Vec d) volume) :=
      SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
        rw [map_comap_subtype_coe hU]; infer_instance)
    have h3 := (h2.stronglyMeasurable.integral_prod_right'
      (ν := Measure.comap ((↑) : U → Vec d) volume)).measurable
    convert h3 using 2 with j
    have h4 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := U)
      (f := fun x ↦ j x i k * ψ x) fun x hx ↦ by
        rw [Function.notMem_support.1 fun h ↦ hx (hs h), mul_zero]
    exact h4.symm.trans (integral_subtype_comap hU fun x ↦ j x i k * ψ x).symm
  exact h ht

/-- The `σ`-algebra of the values of the shells `k` on the sets `A k`. -/
@[expose] def shellObs (A : ℤ → Set (Vec d)) : MeasurableSpace (ℤ → ShellField d) :=
  ⨆ k, (shellValues (A k)).comap fun ω ↦ ω k

theorem comap_le_shellObs (A : ℤ → Set (Vec d)) (k : ℤ) :
    ((shellValues (A k)).comap fun ω : ℤ → ShellField d ↦ ω k) ≤ shellObs A :=
  le_iSup (fun k ↦ (shellValues (A k)).comap fun ω : ℤ → ShellField d ↦ ω k) k

theorem shellObs_mono {A B : ℤ → Set (Vec d)} (h : ∀ k, A k ⊆ B k) : shellObs A ≤ shellObs B :=
  iSup_mono fun k ↦ MeasurableSpace.comap_mono (shellValues_mono (h k))

theorem shellObs_le (A : ℤ → Set (Vec d)) :
    shellObs A ≤ (inferInstance : MeasurableSpace (ℤ → ShellField d)) :=
  iSup_le fun k ↦ (MeasurableSpace.comap_mono (shellValues_le _)).trans
    (measurable_pi_apply k).comap_le

theorem completion_mono {Ω : Type*} {m m' : MeasurableSpace Ω} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : m ≤ m') : completion μ m ≤ completion μ m' := sup_le_sup_right h _

/-- An event of the completion agrees almost surely with an event of the `σ`-algebra. -/
theorem completion_le_eventuallyMeasurableSpace {Ω : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) : completion μ m ≤ eventuallyMeasurableSpace m (ae μ) :=
  sup_le le_eventuallyMeasurableSpace (MeasurableSpace.generateFrom_le fun _ hs ↦
    ⟨∅, @MeasurableSet.empty _ m, ae_eq_empty.2 hs⟩)

/-- Independence passes to the completions by the null sets of a dominating measure. -/
theorem indep_completion_of_ac {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
    {μ ν : Measure Ω} (hν : ν ≪ μ) (h : Indep m₁ m₂ ν) :
    Indep (completion μ m₁) (completion μ m₂) ν := by
  have hle (m : MeasurableSpace Ω) : @completion Ω mΩ μ m ≤ @completion Ω mΩ ν m :=
    sup_le_sup_left (MeasurableSpace.generateFrom_mono fun _ hs ↦ hν hs) _
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left (indep_completion h) (hle _)) (hle _)

variable [NeZero d]

/-- (T1) joined over the shells: observations at distance `√d 3^k` in the shell `k`, one of which is
at this distance from the ball of the tilt if `k ∈ I`, are independent under the tilted law. -/
theorem indep_shellObs_shellTilt (cstar : ℝ) (hcstar : 0 < cstar) (M : ABKModel d) {γ : ℝ}
    (hM : IsShellModel M γ cstar) (r : ℕ) (x₀ : Vec d) (I : Finset ℤ) (K : ℝ) {A B : ℤ → Set (Vec d)}
    (hA : ∀ k, MeasurableSet (A k)) (hB : ∀ k, MeasurableSet (B k))
    (hAB : ∀ k, ∀ x ∈ A k, ∀ y ∈ B k, Real.sqrt d * 3 ^ k ≤ vecNorm (x - y))
    (hI : ∀ k ∈ I,
      (∀ x ∈ A k, ∀ y ∈ euclideanBall x₀ ((3 : ℝ) ^ (k + r)), Real.sqrt d * 3 ^ k ≤ vecNorm (x - y)) ∨
      ∀ x ∈ B k, ∀ y ∈ euclideanBall x₀ ((3 : ℝ) ^ (k + r)),
        Real.sqrt d * 3 ^ k ≤ vecNorm (x - y)) :
    Indep (completion M.P.toMeasure (shellObs A)) (completion M.P.toMeasure (shellObs B))
      (shellTilt M cstar r x₀ I K) := by
  obtain ⟨hprob, hind, -, hout⟩ := shellTilt_spec cstar hcstar M hM r x₀ I K
  have hac : shellTilt M cstar r x₀ I K ≪ M.P.toMeasure := by
    unfold shellTilt; exact tilted_absolutelyContinuous _ _
  refine indep_completion_of_ac hac ?_
  refine Algsuperdiff.Probability.indep_iSup_of_indep_of_iIndep
    (κ := fun k ↦ MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)
    hind.iIndep (fun k ↦ (measurable_pi_apply k).comap_le)
    (fun k ↦ MeasurableSpace.comap_mono (shellValues_le _))
    (fun k ↦ MeasurableSpace.comap_mono (shellValues_le _)) fun k ↦ ?_
  refine (Algsuperdiff.Probability.indep_comap_iff_indep_map (measurable_pi_apply k).aemeasurable
    (shellValues_le _) (shellValues_le _)).2 ?_
  by_cases hk : k ∈ I
  · have hsymm {S T : Set (Vec d)}
        (h : ∀ x ∈ S, ∀ y ∈ T, Real.sqrt d * 3 ^ k ≤ vecNorm (x - y)) :
        ∀ x ∈ T, ∀ y ∈ S, Real.sqrt d * 3 ^ k ≤ vecNorm (x - y) := fun x hx y hy ↦ by
      have h1 := Algsuperdiff.Section5.Support.vecNorm_smul (-1) (y - x)
      rw [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] at h1
      exact (h y hy x hx).trans_eq h1.symm
    rcases hI k hk with h | h
    · exact (shellTilt_local cstar hcstar M hM r x₀ I K hk (hA k) (hB k) fun x hx y hy ↦
        hy.elim (hAB k x hx y) (h x hx y)).2
    · exact (shellTilt_local cstar hcstar M hM r x₀ I K hk (hB k) (hA k) fun x hx y hy ↦
        hy.elim (hsymm (hAB k) x hx y) (h x hx y)).2.symm
  · rw [hout k hk]
    exact indep_shellValues M hM k (hA k) (hB k) (hAB k)

/-- An observation has the same law under the tilts of `I` and of `I' ⊆ I` if, for every
`k ∈ I ∖ I'`, it reads the shell `k` at distance `√d 3^k` from the ball of the tilt. -/
theorem shellTilt_apply_eq (cstar : ℝ) (hcstar : 0 < cstar) (M : ABKModel d) {γ : ℝ}
    (hM : IsShellModel M γ cstar) (r : ℕ) (x₀ : Vec d) {I I' : Finset ℤ} (hII : I' ⊆ I) (K : ℝ)
    {A : ℤ → Set (Vec d)} (hA : ∀ k, MeasurableSet (A k))
    (hI : ∀ k ∈ I, k ∉ I' → ∀ x ∈ A k, ∀ y ∈ euclideanBall x₀ ((3 : ℝ) ^ (k + r)),
      Real.sqrt d * 3 ^ k ≤ vecNorm (x - y)) {E : Set (ℤ → ShellField d)}
    (hE : MeasurableSet[completion M.P.toMeasure (shellObs A)] E) :
    shellTilt M cstar r x₀ I K E = shellTilt M cstar r x₀ I' K E := by
  obtain ⟨hprob, hind, hin, hout⟩ := shellTilt_spec cstar hcstar M hM r x₀ I K
  obtain ⟨hprob', hind', hin', hout'⟩ := shellTilt_spec cstar hcstar M hM r x₀ I' K
  set Q := shellTilt M cstar r x₀ I K with hQ
  set Q' := shellTilt M cstar r x₀ I' K with hQ'
  have h1 (k : ℤ) (S : Set (ShellField d)) (hS : MeasurableSet[shellValues (A k)] S) :
      Q.map (fun ω ↦ ω k) S = Q'.map (fun ω ↦ ω k) S := by
    by_cases hk : k ∈ I
    · by_cases hk' : k ∈ I'
      · rw [hin k hk, hin' k hk']
      · rw [hout' k hk']
        exact (shellTilt_local cstar hcstar M hM r x₀ I K hk (hA k) MeasurableSet.empty
          fun x hx y hy ↦ hy.elim (fun h ↦ h.elim) (hI k hk hk' x hx y)).1 S hS
    · rw [hout k hk, hout' k fun h ↦ hk (hII h)]
  have h2 (F : Set (ℤ → ShellField d)) (hF : MeasurableSet[shellObs A] F) : Q F = Q' F := by
    let m (k : ℤ) : MeasurableSpace (ℤ → ShellField d) :=
      (shellValues (A k)).comap fun ω ↦ ω k
    refine ext_on_measurableSpace_of_generate_finite _
      (piiUnionInter (fun k ↦ {s | MeasurableSet[m k] s}) Set.univ) ?_ (shellObs_le A)
      ?_ (isPiSystem_piiUnionInter _ (fun k ↦ @MeasurableSpace.isPiSystem_measurableSet _ (m k)) _)
      (by simp) hF
    · rintro _ ⟨t, -, f, hf, rfl⟩
      have hκ (k : ℤ) (hk : k ∈ t) : MeasurableSet[MeasurableSpace.comap
          (fun ω : ℤ → ShellField d ↦ ω k) inferInstance] (f k) :=
        MeasurableSpace.comap_mono (shellValues_le _) _ (hf k hk)
      rw [hind.iIndep.meas_biInter hκ, hind'.iIndep.meas_biInter hκ]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      obtain ⟨S, hS, hSf⟩ := hf k hk
      have h3 := h1 k S hS
      rwa [Measure.map_apply (measurable_pi_apply k) (shellValues_le _ _ hS),
        Measure.map_apply (measurable_pi_apply k) (shellValues_le _ _ hS), hSf] at h3
    · exact (iSup_univ (f := m)).symm.trans (generateFrom_piiUnionInter_measurableSet m _).symm
  have hac (J : Finset ℤ) : shellTilt M cstar r x₀ J K ≪ M.P.toMeasure := by
    unfold shellTilt; exact tilted_absolutelyContinuous _ _
  obtain ⟨F, hF, hEF⟩ := completion_le_eventuallyMeasurableSpace (shellObs A) M.P.toMeasure E hE
  rw [measure_congr ((hac _).ae_le hEF), h2 F hF]
  exact (measure_congr ((hac _).ae_le hEF)).symm

end QuenchedIntermittency.OrderTiltEvent
