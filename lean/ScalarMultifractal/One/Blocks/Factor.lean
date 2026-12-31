module

public import AnomalousScaling.Frozen.Defs.sigmaLE
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import AnomalousScaling.Exports.ShellPolish

/-! # Measurability of local functions of the environment (Section 14.1, Step 2b)

A Borel function of the environment which, on an event of probability one, depends only on the shells
`k ≤ l` on `U`, is `𝓕_{≤l}(U)`-measurable. The space of environments is standard Borel; so this is
the theorem of Blackwell on the atoms of a countably generated `σ`-algebra. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace ScalarMultifractal.One.Blocks

private theorem exists_measurableSet_comap {Ω Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z] {G : Set Ω} (hG : MeasurableSet G) {g : Ω → Z}
    (hg : Measurable g) {s : Set Ω} (hs : MeasurableSet s)
    (h : ∀ ω ∈ G, ∀ ω' ∈ G, g ω = g ω' → ω ∈ s → ω' ∈ s) :
    ∃ u, MeasurableSet u ∧ s ∩ G = g ⁻¹' u ∩ G := by
  have := hG.standardBorel
  let gG (ω : G) : Z := g ω
  have hgG : Measurable gG := hg.comp measurable_subtype_coe
  let t := gG '' (Subtype.val ⁻¹' s)
  have ht : gG ⁻¹' t = Subtype.val ⁻¹' s :=
    (Set.subset_preimage_image _ _).antisymm' fun ω ⟨ω', h1, h2⟩ ↦ h ω' ω'.2 ω ω.2 h2 h1
  obtain ⟨u, hu, hut⟩ := hgG.measurableSet_preimage_iff_preimage_val.1
    (ht ▸ measurable_subtype_coe hs : MeasurableSet (gG ⁻¹' t))
  refine ⟨u, hu, Set.ext fun ω ↦ and_congr_left fun hω ↦ ?_⟩
  have h1 : (⟨ω, hω⟩ : G) ∈ gG ⁻¹' t ↔ ω ∈ s := by rw [ht]; rfl
  exact h1.symm.trans (Set.ext_iff.1 hut ⟨g ω, ⟨ω, hω⟩, rfl⟩).symm

/-- **Local functions are measurable for the local `σ`-algebra.** -/
theorem measurable_sigmaLE_of_local {d : ℕ} (M : ABKModel d) {l : ℤ} {U : Set (Vec d)} {Y : Type*}
    [MeasurableSpace Y] {f : (ℤ → ShellField d) → Y} (hf : Measurable f) {G : Set (ℤ → ShellField d)}
    (hG : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ G)
    (h : ∀ ω ∈ G, ∀ ω' ∈ G, (∀ k ≤ l, ∀ x ∈ U, ω k x = ω' k x) → f ω = f ω') :
    Measurable[sigmaLE M l U] f := by
  obtain ⟨D, hDU, hD, hUD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace U).exists_countable_dense_subset
  have := hD.to_subtype
  have : StandardBorelSpace (Mat d) := inferInstanceAs (StandardBorelSpace (Fin d → Fin d → ℝ))
  let g (ω : ℤ → ShellField d) (p : {k : ℤ // k ≤ l} × D) : Mat d := ω p.1 p.2
  have hg : Measurable g := measurable_pi_iff.2 fun p ↦
    (ShellField.measurable_eval p.2.1).comp (measurable_pi_apply p.1.1)
  have hgm : Measurable[⨆ k ≤ l, ⨆ x ∈ U,
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance] g :=
    (@measurable_pi_iff _ _ _ (_) _ _).2 fun p ↦
    measurable_iff_comap_le.2 (le_iSup₂_of_le p.1.1 p.1.2 (le_iSup₂_of_le p.2.1 (hDU p.2.2) le_rfl))
  have hN := ae_iff.1 hG
  let G' := (toMeasurable M.P.toMeasure Gᶜ)ᶜ
  have hG' : MeasurableSet G' := (measurableSet_toMeasurable _ _).compl
  have hGG : G' ⊆ G := Set.compl_subset_comm.1 (subset_toMeasurable _ _)
  have hN' : M.P.toMeasure G'ᶜ = 0 := by rw [compl_compl, measure_toMeasurable]; exact hN
  intro s hs
  obtain ⟨u, hu, hsu⟩ := exists_measurableSet_comap hG' hg (hf hs) fun ω hω ω' hω' e h1 ↦ by
    change f ω' ∈ s
    refine (h ω (hGG hω) ω' (hGG hω') fun k hk x hx ↦ ?_) ▸ h1
    exact Set.EqOn.closure (s := D) (fun y hy ↦ congrFun e (⟨k, hk⟩, ⟨y, hy⟩))
      (ω k).1.1.continuous (ω' k).1.1.continuous (hUD hx)
  have hnull (t : Set (ℤ → ShellField d)) (ht : t ⊆ G'ᶜ) : MeasurableSet[sigmaLE M l U] t :=
    (le_sup_right : _ ≤ sigmaLE M l U) _
      (MeasurableSpace.measurableSet_generateFrom (measure_mono_null ht hN'))
  rw [show f ⁻¹' s = (g ⁻¹' u \ (g ⁻¹' u ∩ G'ᶜ)) ∪ (f ⁻¹' s ∩ G'ᶜ) by
    rw [Set.sdiff_self_inter, Set.sdiff_compl, ← hsu, Set.inter_union_compl]]
  exact @MeasurableSet.union _ (sigmaLE M l U) _ _ (@MeasurableSet.diff _ (sigmaLE M l U) _ _
    ((le_sup_left : _ ≤ sigmaLE M l U) _ (hgm hu)) (hnull _ Set.inter_subset_right))
    (hnull _ Set.inter_subset_right)

end ScalarMultifractal.One.Blocks
