module

public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import AnomalousScaling.Frozen.Defs.completion
public import Algsuperdiff.Section3.Model
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The probability space of Step 3

AZ proof of Proposition `p.oneshell`(b), Step 3 (`sections/13-first-order.tex:340-356`). A sample
`(ω, j', j'')` has the law `P ⊗ (ν_k ⊗ ν_k)`, `ν_k` the law of the shell `k`. The fresh shell `ω_k`
is independent of `(ω_{i ≠ k}, j', j'')`, and `j'` of `(ω, j'')`. Two facts on the conditional
norm turn the centred bounds into integrals over events of the lower shells.
-/

public section

open MeasureTheory ProbabilityTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

section CondNorm

variable {Ω : Type*} {G mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}

/-- A conditional norm is bounded as soon as the moments on the events of `G` are. -/
theorem os3_foCondNorm_le [IsFiniteMeasure μ] (hG : G ≤ mΩ) {q : ℝ} (hq : 0 < q)
    {X : Ω → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ A, MeasurableSet[G] A → ∫⁻ ω in A, X ω ^ q ∂μ ≤ b ^ q * μ A) :
    @foCondNorm Ω mΩ G μ q X ≤ᵐ[μ] fun _ ↦ b := by
  have h1 : μ⁻[fun ω ↦ X ω ^ q | G] ≤ᵐ[μ.trim hG] fun _ ↦ b ^ q := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_condLExp _ _ _)
      fun A hA _ ↦ ?_
    rw [setLIntegral_const, trim_measurableSet_eq hG hA,
      setLIntegral_trim hG (measurable_condLExp _ _ _) hA, setLIntegral_condLExp hG μ _ hA]
    exact h A hA
  filter_upwards [ae_le_of_ae_le_trim h1] with ω hω
  calc _ ≤ (b ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow hω (one_div_nonneg.2 hq.le)
    _ = b := by rw [one_div, ENNReal.rpow_rpow_inv hq.ne']

/-- A bound on the conditional `L^16` norm bounds the `L^4` norm on every event of `G`. -/
theorem os3_eLpNorm_restrict_le [IsFiniteMeasure μ] (hG : G ≤ mΩ) {T : Ω → ℝ≥0∞}
    (hT : Measurable[mΩ] T) {b : ℝ≥0∞}
    (h : @foCondNorm Ω mΩ G μ 16 T ≤ᵐ[μ] fun _ ↦ b) {A : Set Ω} (hA : MeasurableSet[G] A) :
    eLpNorm T 4 (μ.restrict A) ≤ b * μ A ^ (1 / 4 : ℝ) := by
  have h16 : ∫⁻ ω in A, T ω ^ (16 : ℝ) ∂μ ≤ b ^ (16 : ℝ) * μ A := by
    rw [← setLIntegral_condLExp hG μ _ hA, ← setLIntegral_const]
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [h] with ω hω
    have := ENNReal.rpow_le_rpow hω (show (0 : ℝ) ≤ 16 by norm_num)
    rwa [foCondNorm, one_div, ENNReal.rpow_inv_rpow (by norm_num)] at this
  have h1 : eLpNorm T 16 (μ.restrict A) ≤ b * μ A ^ (1 / 16 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hT.aestronglyMeasurable]
    simp only [enorm_eq_self, ENNReal.toReal_ofNat]
    refine (ENNReal.rpow_le_rpow h16 (by norm_num)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 4) (q := 16) (by norm_num)
    hT.aestronglyMeasurable).trans ?_
  rw [Measure.restrict_apply_univ]
  refine (mul_le_mul_left h1 _).trans_eq ?_
  rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

/-- An event of a completion agrees almost surely with an event of the σ-algebra. -/
theorem os3_exists_ae_eq_of_completion {m : MeasurableSpace Ω} {s : Set Ω}
    (hs : MeasurableSet[@AnomalousScaling.completion Ω mΩ μ m] s) : ∃ t, MeasurableSet[m] t ∧ s =ᵐ[μ] t := by
  have h : @AnomalousScaling.completion Ω mΩ μ m ≤ @eventuallyMeasurableSpace Ω m (ae μ) _ :=
    sup_le le_eventuallyMeasurableSpace (MeasurableSpace.generateFrom_le fun u hu ↦
      ⟨∅, @MeasurableSet.empty Ω m, ae_eq_empty.2 hu⟩)
  exact h s hs

end CondNorm

/-! ### Independence on a product -/

section Product

variable {Ω β γ δ : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Independence survives the adjunction of an independent coordinate. -/
theorem os3_indepFun_prod {ρ : Measure β} [IsProbabilityMeasure ρ] {f : Ω → γ} {g : Ω → δ}
    (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g P) :
    IndepFun (fun p : Ω × β ↦ (f p.1, p.2)) (fun p ↦ g p.1) (P.prod ρ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro u v hu hv
  have h1 : Measurable fun p : Ω × β ↦ (f p.1, p.2) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  have h2 : MeasurableSet ((fun p : Ω × β ↦ g p.1) ⁻¹' v) := (hg.comp measurable_fst) hv
  have h3 : (P.prod ρ) ((fun p : Ω × β ↦ g p.1) ⁻¹' v) = P (g ⁻¹' v) := by
    rw [show (fun p : Ω × β ↦ g p.1) ⁻¹' v = (g ⁻¹' v) ×ˢ Set.univ by ext; simp,
      Measure.prod_prod, measure_univ, mul_one]
  have e : ∀ y : β, (fun x ↦ (x, y)) ⁻¹' ((fun p : Ω × β ↦ (f p.1, p.2)) ⁻¹' u ∩
      (fun p : Ω × β ↦ g p.1) ⁻¹' v) = f ⁻¹' ((fun c ↦ (c, y)) ⁻¹' u) ∩ g ⁻¹' v :=
    fun y ↦ rfl
  have e1 : ∀ y : β, (fun x ↦ (x, y)) ⁻¹' ((fun p : Ω × β ↦ (f p.1, p.2)) ⁻¹' u) =
      f ⁻¹' ((fun c ↦ (c, y)) ⁻¹' u) := fun y ↦ rfl
  have hm : Measurable fun y : β ↦ P (f ⁻¹' ((fun c ↦ (c, y)) ⁻¹' u)) :=
    measurable_measure_prodMk_right (μ := P) ((hf.comp measurable_fst).prodMk measurable_snd hu)
  rw [h3, Measure.prod_apply_symm ((h1 hu).inter h2), Measure.prod_apply_symm (h1 hu)]
  simp only [e, e1]
  rw [← lintegral_mul_const _ hm]
  exact lintegral_congr fun y ↦
    h.measure_inter_preimage_eq_mul _ _ (measurable_prodMk_right hu) hv

/-- The second coordinate of three is independent of the other two. -/
theorem os3_indepFun_copy {ν : Measure β} [IsProbabilityMeasure ν] :
    IndepFun (fun p : Ω × β × β ↦ (p.1, p.2.2)) (fun p ↦ p.2.1) (P.prod (ν.prod ν)) ∧
      (P.prod (ν.prod ν)).map (fun p ↦ p.2.1) = ν := by
  have h2 : Measurable fun p : Ω × β × β ↦ p.2.1 := measurable_snd.fst
  have h1 : Measurable fun p : Ω × β × β ↦ (p.1, p.2.2) := measurable_fst.prodMk measurable_snd.snd
  have hlaw : (P.prod (ν.prod ν)).map (fun p ↦ p.2.1) = ν := by
    change (P.prod (ν.prod ν)).map (Prod.fst ∘ Prod.snd) = ν
    rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨?_, hlaw⟩
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro u v hu hv
  have hv' : (P.prod (ν.prod ν)) ((fun p ↦ p.2.1) ⁻¹' v) = ν v := by
    rw [← Measure.map_apply h2 hv, hlaw]
  rw [hv', Measure.prod_apply ((h1 hu).inter (h2 hv)), Measure.prod_apply (h1 hu)]
  have e : ∀ x : Ω, Prod.mk x ⁻¹' ((fun p : Ω × β × β ↦ (p.1, p.2.2)) ⁻¹' u ∩
      (fun p ↦ p.2.1) ⁻¹' v) = v ×ˢ (Prod.mk x ⁻¹' u) := fun x ↦ by
    ext y
    exact and_comm
  have e1 : ∀ x : Ω, Prod.mk x ⁻¹' ((fun p : Ω × β × β ↦ (p.1, p.2.2)) ⁻¹' u) =
      Set.univ ×ˢ (Prod.mk x ⁻¹' u) := fun x ↦ by
    ext y
    exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  simp only [e, e1, Measure.prod_prod, measure_univ, one_mul]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hu), mul_comm]

end Product

/-! ### The shells -/

section Shells

variable {d : ℕ} (M : ABKModel d) (k : ℤ)

/-- The shells other than `k` are independent of the shell `k`. -/
theorem os3_indepFun_shells :
    IndepFun (fun (ω : ℤ → ShellField d) (i : {i : ℤ // i ≠ k}) ↦ ω i) (fun ω ↦ ω k)
      M.P.toMeasure := by
  have hm : ∀ i, Measurable fun ω : ℤ → ShellField d ↦ ω i := measurable_pi_apply
  have H := indep_iSup_of_disjoint (m := fun i ↦ MeasurableSpace.comap
    (fun ω : ℤ → ShellField d ↦ ω i) inferInstance) (fun i ↦ (hm i).comap_le)
    M.shellPrefix.independent.iIndep (S := {k}ᶜ) (T := {k}) disjoint_compl_left
  refine (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le H ?_ ?_)
  · refine measurable_iff_comap_le.1 (@Measurable.of_eval _ _ _ (_) _ _ fun i ↦ ?_)
    exact (comap_measurable _).mono (le_iSup₂_of_le i.1 i.2 le_rfl) le_rfl
  · exact le_iSup₂_of_le k rfl le_rfl

end Shells

end AnomalousScaling.FirstOrder
