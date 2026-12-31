module

public import MatrixChaos.Energy.Sub.Centering
public import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
import MatrixChaos.Energy.Sub.SpatialIntegral
import MatrixChaos.Energy.Sub.VonBahrEsseen
import MatrixChaos.Separable.Restart.Independence
import MatrixChaos.Kernel.K2
import MatrixChaos.Common.Law.NullSets

/-! The moment estimate for the sum of increments on a spatially separated family. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}

/-- Spatially separated, conditionally centered increments satisfy the von Bahr–Esseen bound.
Each section is measurable after revealing the augmented past and its own restart band, and
has mean zero given any enlargement of the past independent of that band's value. -/
theorem integral_abs_sum_separated_rpow_le
    (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ)
    {ι : Type*} (T : Finset ι) (Q : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hQ : ∀ a, MeasurableSet (Q a)) (hQb : ∀ a, Bornology.IsBounded (Q a))
    (s : ℝ≥0) (hsep : ∀ a b, a ≠ b → ∀ x ∈ Q a, ∀ y ∈ Q b, Real.exp (-(s : ℝ)) ≤ ‖x - y‖)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    {D : Ω → EuclideanSpace ℝ (Fin d) → ℝ} (hDm : Measurable (Function.uncurry D))
    {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2)
    (hD : ∀ a, MemLp (fun p : Ω × EuclideanSpace ℝ (Fin d) => f p.2 * D p.1 p.2)
      (ENNReal.ofReal q) (P.prod (volume.restrict (Q a)))) :
    let past := augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t)) s
    letI : MeasurableSpace Ω := mΩ
    let B (x : EuclideanSpace ℝ (Fin d)) : Ω → Matrix (Fin d) (Fin d) ℝ :=
      sepChaos (Separable.isSepNoise_restart hX s (SatisfiesK2.satisfiesK1 hd hk).1)
        β 1 (Real.exp (s : ℝ) • x)
    (∀ x (m : MeasurableSpace Ω), m ≤ mΩ → past ≤ m → Measurable[m] (B x) →
      Measurable[m] (fun ω => D ω x)) →
    (∀ x (m : MeasurableSpace Ω), m ≤ mΩ → past ≤ m →
      Indep (MeasurableSpace.comap (B x) inferInstance) m P →
      P[(fun ω => D ω x) | m] =ᵐ[P] 0) →
    (∫ ω, |∑ a ∈ T, ∫ x in Q a, f x * D ω x| ^ q ∂P) ≤
      2 * ∑ a ∈ T, ∫ ω, |∫ x in Q a, f x * D ω x| ^ q ∂P := by
  classical
  intro past B hmeas hcenter
  have hk0 : k₀ 0 = 1 := Kernel.k2_apply_zero hk
  let _ : MeasurableSpace Ω := mΩ
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let m (a : Option ι) : MeasurableSpace Ω := a.elim past fun a =>
    MeasurableSpace.comap (fun ω (x : Q a) => B x ω) inferInstance
  have hind : iIndep m P := by
    have H := Separable.iIndep_sepChaos_spatial_bands_past hX hd hk hk0 β s
      (fun _ : ι => s + 1) (fun _ => le_self_add) (fun a (x : Q a) => x.val)
      (fun a b hab x y => hsep a b hab x x.property y y.property)
    simpa only [m, past, B, add_tsub_cancel_left] using H
  have hm (a : Option ι) : m a ≤ mΩ := by
    cases a with
    | none => exact (augmentedFiltration P X _).le s
    | some a =>
      exact (Measurable.of_eval fun x : Q a => by
        dsimp only [B]
        exact AEEqFun.measurable _).comap_le
  let G (U : Set ι) : MeasurableSpace Ω := ⨆ a ∈ {b : Option ι | b = none ∨ ∃ j ∈ U, b = some j}, m a
  have hpast (U : Set ι) : past ≤ G U := le_iSup₂ (f := fun a _ => m a) none (Or.inl rfl)
  have hG (U : Set ι) : G U ≤ mΩ := iSup₂_le fun a _ => hm a
  have hB (U : Set ι) {a : ι} (ha : a ∈ U) (x : Q a) : Measurable[G U] (B x) := by
    have hx : Measurable[m (some a)] (B x) :=
      (measurable_pi_apply x).comp (comap_measurable (fun ω (y : Q a) => B y ω))
    exact hx.mono (le_iSup₂ (f := fun a _ => m a) (some a) (Or.inr ⟨a, ha, rfl⟩)) le_rfl
  have hBi (U : Set ι) {a : ι} (ha : a ∉ U) (x : Q a) :
      Indep (MeasurableSpace.comap (B x) inferInstance) (G U) P := by
    have hdis : Disjoint ({some a} : Set (Option ι)) {b | b = none ∨ ∃ j ∈ U, b = some j} := by
      refine Set.disjoint_left.2 ?_
      intro b hb h
      rw [mem_singleton_iff.mp hb] at h
      rcases h with h | ⟨j, hj, hj'⟩
      · cases h
      · exact ha ((Option.some.inj hj').symm ▸ hj)
    have H := indep_iSup_of_disjoint hm hind hdis
    simp only [iSup_singleton] at H
    exact indep_of_indep_of_le_left H
      ((measurable_pi_apply x).comp (comap_measurable (fun ω (y : Q a) => B y ω))).comap_le
  let W (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := f x * D ω x
  let Z (a : ι) (ω : Ω) := ∫ x in Q a, W ω x
  have hWm : Measurable (Function.uncurry W) := (hfm.comp measurable_snd).mul hDm
  let (a : ι) : IsFiniteMeasure (volume.restrict (Q a)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (hQb a).measure_lt_top (μ := volume)⟩
  have hZ (a : ι) : MemLp (Z a) (ENNReal.ofReal q) P :=
    (memLp_spatialIntegral hq.le hWm (hD a)).1
  have hZm (U : Set ι) {a : ι} (ha : a ∈ U) : AEStronglyMeasurable[G U] (Z a) P := by
    let F (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := (Q a).indicator (W ω) x
    have hFm : Measurable (Function.uncurry F) := by
      convert hWm.indicator (measurable_snd (hQ a)) using 1
      funext p
      by_cases hp : p.2 ∈ Q a <;> simp [F, hp, Function.uncurry]
    have hsec (x : EuclideanSpace ℝ (Fin d)) : Measurable[G U] fun ω => F ω x := by
      by_cases hx : x ∈ Q a
      · simpa only [F, Set.indicator_of_mem hx, W] using
          (hmeas x (G U) (hG U) (hpast U) (hB U ha ⟨x, hx⟩)).const_mul (f x)
      · simpa only [F, Set.indicator_of_notMem hx] using (@measurable_const ℝ Ω _ (G U) (0 : ℝ))
    have hh := aestronglyMeasurable_spatialIntegral (P := P) (μ := volume.restrict (Q a)) (hG U) hFm hsec
    refine hh.congr (.of_forall fun ω => integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem (hQ a)] with x hx
    exact Set.indicator_of_mem hx _
  have hZc (U : Set ι) {a : ι} (ha : a ∉ U) : P[Z a | G U] =ᵐ[P] 0 := by
    refine condExp_spatialIntegral_eq_zero (hG U) ((hD a).integrable (by simpa using hq.le)) ?_
    filter_upwards [ae_restrict_mem (hQ a)] with x hx
    have H := hcenter x (G U) (hG U) (hpast U) (hBi U ha ⟨x, hx⟩)
    exact (condExp_smul (f x) _ _).trans (H.mono fun ω hh => by
      change f x * _ = 0
      rw [hh, Pi.zero_apply, mul_zero])
  have hZsum (U : Set ι) (V : Finset ι) (hV : (V : Set ι) ⊆ U) :
      AEStronglyMeasurable[G U] (∑ b ∈ V, Z b) P := by
    induction V using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (aestronglyMeasurable_zero : AEStronglyMeasurable[G U] (0 : Ω → ℝ) P)
    | @insert b V hb ih =>
      rw [Finset.sum_insert hb]
      exact (hZm U (hV (Finset.mem_insert_self _ _))).add
        (ih fun a ha => hV (Finset.mem_insert_of_mem ha))
  change (∫ ω, |∑ a ∈ T, Z a ω| ^ q ∂P) ≤ 2 * ∑ a ∈ T, ∫ ω, |Z a ω| ^ q ∂P
  induction T using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : q ≠ 0)]
  | @insert a T ha ih =>
    have hLm : AEStronglyMeasurable[G (T : Set ι)] (∑ b ∈ T, Z b) P :=
      hZsum (T : Set ι) T Subset.rfl
    have hLp : MemLp (∑ b ∈ T, Z b) (ENNReal.ofReal q) P :=
      memLp_finsetSum' T fun b _ => hZ b
    have H := integral_abs_add_rpow_le_of_condExp_eq_zero (hG (T : Set ι)) hq hq' hLm hLp
      (hZ a) (hZc (T : Set ι) ha)
    simp only [Finset.sum_apply] at H
    simp only [Finset.sum_insert ha]
    simp_rw [add_comm (Z a _)]
    linarith only [H, ih]

variable
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The sum of energy increments on spatial sets separated at the restart scale satisfies
the von Bahr–Esseen bound. -/
theorem integral_abs_sum_energyIncrements_rpow_le
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ) (hE : IsJointVersion hX β E)
    {ι : Type*} (T : Finset ι) (Q : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hQ : ∀ a, MeasurableSet (Q a)) (hQb : ∀ a, Bornology.IsBounded (Q a))
    (s : ℝ≥0) (hsep : ∀ a b, a ≠ b → ∀ x ∈ Q a, ∀ y ∈ Q b, Real.exp (-(s : ℝ)) ≤ ‖x - y‖)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f) (hfb : ∀ x, |f x| ≤ 1)
    (i j : Fin d) {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2) :
    let D (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := f x *
      (energyDensity σS2 σΩ2 β E (s + 1) ω x i j - energyDensity σS2 σΩ2 β E s ω x i j)
    (∫ ω, |∑ a ∈ T, ∫ x in Q a, D ω x| ^ q ∂P) ≤
      2 * ∑ a ∈ T, ∫ ω, |∫ x in Q a, D ω x| ^ q ∂P := by
  let hk₁ := SatisfiesK2.satisfiesK1 hd hk
  have hk0 : k₀ 0 = 1 := Kernel.k2_apply_zero hk
  intro D
  let Δ (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :=
    energyDensity σS2 σΩ2 β E (s + 1) ω x i j - energyDensity σS2 σΩ2 β E s ω x i j
  have hΔm : Measurable (Function.uncurry Δ) :=
    (measurable_energyDensity_apply hE (s + 1) i j).sub (measurable_energyDensity_apply hE s i j)
  refine integral_abs_sum_separated_rpow_le (hX := hX) (β := β) hd hk T Q hQ hQb s hsep
    hfm hΔm hq hq' ?_ ?_ ?_
  · intro a
    let : IsFiniteMeasure (volume.restrict (Q a)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using (hQb a).measure_lt_top (μ := volume)⟩
    have hmem (t : ℝ≥0) := memLp_weighted_energyDensity hd hS hΩ hne hk₁ hk0 hE t
      (μ := volume.restrict (Q a)) hfm hfb i j hq.le
    convert (hmem (s + 1)).sub (hmem s) using 1
    funext p
    simp only [Δ, mul_sub, Pi.sub_apply]
  · intro x m hm hpast hB
    let _ : MeasurableSpace Ω := mΩ
    let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
    let B : Ω → Matrix (Fin d) (Fin d) ℝ :=
      sepChaos (Separable.isSepNoise_restart hX s hk₁.1) β 1 (Real.exp (s : ℝ) • x)
    change Measurable[m] B at hB
    have hAi : Measurable[m] (fun ω => E s ω x) :=
      (Separable.stronglyMeasurable_sepChaos_filtration hX hk0 β hE s x).measurable.mono hpast le_rfl
    have hmult : Measurable[m] fun ω => B ω * E s ω x := by
      let _ : MeasurableSpace Ω := m
      refine Measurable.of_eval fun k => Measurable.of_eval fun l => ?_
      simp only [Matrix.mul_apply]
      exact Finset.measurable_fun_sum _ fun p _ => (hB.eval.eval).mul (hAi.eval.eval)
    have he : (fun ω => E (s + 1) ω x) =ᵐ[P] fun ω => B ω * E s ω x := by
      filter_upwards [hE.2 (s + 1) x, hE.2 s x, Separable.sepChaos_restart_ae hX hk₁ hk0 β s 1 x]
        with ω h₁ h₂ h₃
      simp only [B, h₁, h₃, ← h₂]
    have hEm : Measurable (fun ω => E (s + 1) ω x) :=
      (hE.1 (s + 1)).comp (measurable_id.prodMk measurable_const)
    have hNull : MeasurableSpace.generateFrom {a | MeasurableSet a ∧ P a = 0} ≤ m :=
      le_sup_right.trans hpast
    have hEms := (measurable_sup_nullSets_of_ae_eq hm hEm hmult he).mono
      (sup_le le_rfl hNull) le_rfl
    let _ : MeasurableSpace Ω := m
    simp only [Δ, energyDensity, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply]
    exact (Finset.measurable_fun_sum _ fun k _ => (hEms.eval.eval).mul (hEms.eval.eval)).const_mul _
      |>.sub ((Finset.measurable_fun_sum _ fun k _ => (hAi.eval.eval).mul (hAi.eval.eval)).const_mul _)
  · intro x m hm hpast hB
    exact condExp_energyDensity_sub_eq_zero hd hS hΩ hne hk₁ hk0 hE hm s 1 x i j hpast hB

end MatrixChaos.Energy
