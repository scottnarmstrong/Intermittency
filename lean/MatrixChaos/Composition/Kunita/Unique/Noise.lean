module

public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compSigma
public import MatrixChaos.Frozen.Defs.fieldStochSum
import MatrixChaos.Composition.Instance.Driver
import MatrixChaos.Composition.Kunita.Unique.Main
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Uniqueness for Kunita's equation of the composition noise

For the composition noise `W` (a flow driver for `-W` and the filtration `𝓕_{s,·}`), two continuous
adapted paths `X`, `X'` on `[s, ∞)` with `∑ √g(u_j) ΔW_j (X_{u_j}) → x - X_t` in probability for
every `t ≥ s` agree for all `t ≥ s` almost surely (`sections/01-statements.tex:235`, uniqueness in
Proposition 3.3(i); `sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Filter Set
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

omit mΩ in
private theorem kunita_fieldStochSum_neg {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (c : ℝ≥0 → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (a b : ℝ≥0) (N : ℕ) (ω : Ω) :
    fieldStochSum 0 c (fun u ω y => -V u ω y) X a b N ω = -fieldStochSum 0 c V X a b N ω := by
  simp only [fieldStochSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sub_zero, one_smul, zero_smul, add_zero]
  rw [← smul_neg, neg_sub, neg_sub_neg]

/-- **Uniqueness of continuous adapted solutions of Kunita's equation** for the composition noise. -/
theorem kunita_ae_eq_compNoise (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    {g : ℝ≥0 → ℝ} (hg : Continuous g) (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d))
    {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXc : ∀ ω, ContinuousOn (fun t => X t ω) (Ici s))
    (hXc' : ∀ ω, ContinuousOn (fun t => X' t ω) (Ici s))
    (hXm : ∀ t, s ≤ t → Measurable[compSigma P W s t] (X t))
    (hXm' : ∀ t, s ≤ t → Measurable[compSigma P W s t] (X' t))
    (hXs : ∀ t, s ≤ t → TendstoInMeasure P
      (fun n ω => fieldStochSum 0 (fun u => Real.sqrt (g u)) W X s t (2 ^ n) ω) atTop
      (fun ω => x - X t ω))
    (hXs' : ∀ t, s ≤ t → TendstoInMeasure P
      (fun n ω => fieldStochSum 0 (fun u => Real.sqrt (g u)) W X' s t (2 ^ n) ω) atTop
      (fun ω => x - X' t ω)) :
    ∀ᵐ ω ∂P, ∀ t, s ≤ t → X t ω = X' t ω := by
  have hneg : ∀ {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {t : ℝ≥0}, TendstoInMeasure P
      (fun n ω => fieldStochSum 0 (fun u => Real.sqrt (g u)) W Y s t (2 ^ n) ω) atTop
      (fun ω => x - Y t ω) → TendstoInMeasure P
      (fun n ω => fieldStochSum 0 (fun u => Real.sqrt (g u)) (fun u ω y => -W u ω y) Y s t (2 ^ n) ω)
      atTop (fun ω => Y t ω - x) := fun h ε hε => by
    have e : ∀ a b : EuclideanSpace ℝ (Fin d), edist (-a) (b - x) = edist a (x - b) := fun a b => by
      rw [← edist_neg_neg, neg_neg, neg_sub]
    simpa only [kunita_fieldStochSum_neg, e] using h ε hε
  have hpt : ∀ t, s ≤ t → ∀ᵐ ω ∂P, X t ω = X' t ω := fun t ht => by
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn (isCompact_Icc (a := s) (b := t))
      ((Real.continuous_sqrt.comp hg).continuousOn)
    exact (hW.isFlowDriver_forward hd hQ s t).ae_eq_of_fieldStochSum
      (c := fun u => Real.sqrt (g u)) (B := C) (fun r hr => by simpa using hC r hr) x
      (fun ω => (hXc ω).mono fun r hr => hr.1) (fun ω => (hXc' ω).mono fun r hr => hr.1)
      (fun r hr => hXm r hr.1) (fun r hr => hXm' r hr.1)
      (fun u hu => hneg (hXs u hu.1)) (fun u hu => hneg (hXs' u hu.1)) t ⟨ht, le_rfl⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Ici s)
  have hDs : Subtype.val '' D ⊆ Ici s := fun _ ⟨q, _, hq⟩ => hq ▸ q.2
  have hcl : Ici s ⊆ closure (Subtype.val '' D) := fun t ht => by
    have h1 : (⟨t, ht⟩ : Ici s) ∈ closure D := by
      rw [hDd.closure_eq]
      exact mem_univ _
    rwa [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image] at h1
  filter_upwards [(ae_ball_iff (hDc.image _)).2 fun t ht => hpt t (hDs ht)] with ω hω t ht
  exact Set.EqOn.of_subset_closure hω (hXc ω) (hXc' ω) hDs hcl ht

end MatrixChaos
