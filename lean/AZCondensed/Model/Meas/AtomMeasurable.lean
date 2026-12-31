module

public import AZCondensed.Model.Meas.Atom
public import AZCondensed.Model.Meas.Dirichlet
import Algsuperdiff.Section5.Support.CubeCarrier
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
import Homogenization.Ambient.CoefficientFieldHilbert
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Borel measurability of the atom on a family of continuous coefficients. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 TopologicalSpace
open Algsuperdiff.Section3.Observable Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Model

noncomputable section

variable {d : ℕ}

private theorem measurable_of_countable_strata {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] (S : ℕ → Set Ω) (hS : ∀ n, MeasurableSet (S n))
    (hcover : ∀ ω, ∃ n, ω ∈ S n) (f : Ω → X)
    (hf : ∀ n, Measurable ((S n).domRestrict f)) : Measurable f := by
  intro t ht
  have he : f ⁻¹' t = ⋃ n, f ⁻¹' t ∩ S n := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := hcover x; ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [he]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hi := (hf n) ht
  change MeasurableSet ((Subtype.val : S n → Ω) ⁻¹' (f ⁻¹' t)) at hi
  have hrange : Set.range (Subtype.val : S n → Ω) = S n := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact p.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [← hrange]
  exact (MeasurableEmbedding.subtype_coe (hS n)).measurableSet_preimage.1 hi

private theorem atom_stratum_cover {U : Set (Vec d)} (hU : Bornology.IsBounded U)
    {ν : ℝ} (hν : 0 < ν) {a : CoeffField d} (hc : Continuous a)
    (hs : ∀ x, symmPart (a x) = ν • (1 : Mat d))
    {A : Lp (Mat d) 2 (volume.restrict U)} (hA : (A : CoeffField d) =ᵐ[volume.restrict U] a) :
    ∃ n : ℕ, A ∈ dirichletStratum U (n + 1) := by
  have hop : Continuous (fun x ↦ ‖HilbertVec.applyMat (a x)‖) :=
    ((matToHilbertOperator d).continuous.comp hc).norm
  obtain ⟨C, hC⟩ := hU.isCompact_closure.exists_bound_of_continuousOn hop.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_ge (max C ν⁻¹)
  have hc' : C ≤ (n : ℝ) + 1 := (le_max_left _ _).trans (hn.trans (by linarith))
  have hν' : ((n : ℝ) + 1)⁻¹ ≤ ν := by
    rw [inv_le_comm₀ (by positivity) hν]
    exact (le_max_right _ _).trans (hn.trans (by linarith))
  refine ⟨n, ?_⟩
  have he := ae_restrict_of_ae_restrict_of_subset (μ := volume) subset_closure
    (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC)
  filter_upwards [hA, he] with x hx hC
  refine ⟨?_, fun ξ ↦ ?_⟩
  · rw [hx]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC.trans hc')
  · rw [hx, ← vecDot_matVecMul_symmPart, hs, smul_matVecMul, vecDot_smul_right]
    change ((n : ℝ) + 1)⁻¹ * vecNormSq ξ ≤ ν * vecDot ξ ((1 : Mat d).mulVec ξ)
    rw [Matrix.one_mulVec]
    exact mul_le_mul_of_nonneg_right hν' (vecNormSq_nonneg _)

private theorem continuous_harmonicGradient_on_stratum [NeZero d]
    (D : Domain d) {j : ℝ} (hj : 1 ≤ j)
    (f : h1GraphClosedSubmodule (U := (D : Set (Vec d)))) :
    let U := (D : Set (Vec d))
    let hU : IsOpen U ∧ Bornology.IsBounded U := ⟨D.isOpen, D.isBoundedDomain.isBounded⟩
    Continuous (fun p : {a : Lp (Mat d) 2 (volumeMeasureOn U) //
        IsUniformlyElliptic U a ∧ a ∈ dirichletStratum U j} ↦
      (harmonicExtensionGraph hU p.val p.property.1 f).val.2) := by
  intro U hU
  let L := Lp (Mat d) 2 (volumeMeasureOn U)
  let H := h1GraphClosedSubmodule (U := U)
  let T := {a : L // IsUniformlyElliptic U a ∧ a ∈ dirichletStratum U j}
  let C := {a : L // IsUniformlyElliptic U a}
  let S : Set (C × H) := {p | p.1.val ∈ dirichletStratum U j}
  let P (p : T) : C × H := (⟨p.val, p.property.1⟩, f)
  let F (p : C × H) : H := harmonicExtensionGraph hU p.1.val p.1.property p.2
  have hp : Continuous P := (continuous_subtype_val.subtype_mk _).prodMk continuous_const
  have hc : ContinuousOn F S := continuousOn_harmonicExtensionGraph D hj
  have hf : Continuous (F ∘ P) := hc.comp_continuous hp (fun p ↦ p.property.2)
  have hg : Continuous (fun u : H ↦ u.val.2) := continuous_snd.comp continuous_subtype_val
  exact hg.comp hf

private theorem measurable_borel_subtype_comp {Ω E F : Type*}
    [MeasurableSpace Ω] [TopologicalSpace E] [TopologicalSpace F]
    {s : Set E} {f : Ω → s} {g : s → F}
    (hg : Continuous g) (hf : @Measurable Ω E _ (borel E) (Subtype.val ∘ f)) :
    @Measurable Ω F _ (borel F) (g ∘ f) := by
  have hm : @Measurable Ω s _ (borel s) f := by
    rw [measurable_iff_le_map] at hf ⊢
    rw [show borel s = MeasurableSpace.comap (Subtype.val : s → E) (borel E) from borel_comap,
      MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp]
    exact hf
  exact hg.borel_measurable.comp hm

private theorem measurable_harmonicGradient_on_stratum [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] (D : Domain d) {j : ℝ} (hj : 1 ≤ j)
    (a : Ω → Lp (Mat d) 2 (volumeMeasureOn (D : Set (Vec d))))
    (hm : @Measurable Ω _ _ (borel _) a)
    (ha : ∀ ω, IsUniformlyElliptic (D : Set (Vec d)) (a ω))
    (hstr : ∀ ω, a ω ∈ dirichletStratum D j)
    (f : h1GraphClosedSubmodule (U := (D : Set (Vec d)))) :
    let U := (D : Set (Vec d))
    let hU : IsOpen U ∧ Bornology.IsBounded U := ⟨D.isOpen, D.isBoundedDomain.isBounded⟩
    @Measurable Ω (HilbertVectorL2 U) _ (borel _)
      (fun ω ↦ (harmonicExtensionGraph hU (a ω) (ha ω) f).val.2) := by
  intro U hU
  let L := Lp (Mat d) 2 (volumeMeasureOn U)
  let T := {a : L // IsUniformlyElliptic U a ∧ a ∈ dirichletStratum U j}
  let P (ω : Ω) : T := ⟨a ω, ha ω, hstr ω⟩
  let G (p : T) : HilbertVectorL2 U := (harmonicExtensionGraph hU p.val p.property.1 f).val.2
  have hg : Continuous G := continuous_harmonicGradient_on_stratum D hj f
  have hp : @Measurable Ω L _ (borel L) (Subtype.val ∘ P) := hm
  exact measurable_borel_subtype_comp (f := P) (g := G) hg hp

private theorem measurable_atomRatio {Ω : Type*} [MeasurableSpace Ω] (D : Domain d) (σ : ℝ)
    (a : Ω → Lp (Mat d) 2 (volumeMeasureOn (D : Set (Vec d))))
    (g : Ω → HilbertVectorL2 (D : Set (Vec d)))
    (ha : @Measurable Ω _ _ (borel _) a) (hg : @Measurable Ω _ _ (borel _) g) :
    Measurable (fun ω ↦ vecNormSq (atomFlux D σ (a ω) (g ω)) / atomEnergy D (g ω)) := by
  let U := (D : Set (Vec d))
  let L := Lp (Mat d) 2 (volumeMeasureOn U)
  let H := HilbertVectorL2 U
  let : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have hpair : Measurable (fun ω ↦ (a ω, g ω)) := ha.prodMk hg
  have hF : Measurable (fun p : L × H ↦ atomFlux D σ p.1 p.2) :=
    (continuous_atomFlux D σ).measurable
  have hn : Continuous (vecNormSq (d := d)) := by unfold vecNormSq vecDot; fun_prop
  have he : Continuous (atomEnergy D) := by unfold atomEnergy; fun_prop
  exact (hn.measurable.comp (hF.comp hpair)).div (he.measurable.comp hg)

/-- The variational atom is measurable when the coefficient is continuous in
space with common scalar symmetric part, and its evaluations on the cube are
measurable in the sample. -/
theorem measurable_homogenizationAtom_of_coeff [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (z : Vec d) (j : ℤ) {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (b : Ω → CoeffField d) (hc : ∀ ω, Continuous (b ω))
    (hs : ∀ ω x, symmPart (b ω x) = ν • (1 : Mat d))
    (hm : ∀ x ∈ cube z j, Measurable (fun ω ↦ b ω x)) :
    Measurable (fun ω ↦ homogenizationAtom (cube z j) (b ω) σ) := by
  let U := cube z j
  let D : Domain d := ⟨U, isOpenBoundedConvexDomain_cubeSetAt z j, (cube_isDomain z j).2.2⟩
  let hU : IsOpen U ∧ Bornology.IsBounded U := ⟨D.isOpen, D.isBoundedDomain.isBounded⟩
  let μ := volumeMeasureOn U
  let L := Lp (Mat d) 2 μ
  let H := h1GraphClosedSubmodule (U := U)
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  let : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let B (t : Bool) (ω : Ω) : CoeffField d :=
    if t then fun x ↦ (b ω x).transpose else b ω
  have hBc (t : Bool) (ω : Ω) : Continuous (B t ω) := by
    cases t
    · exact hc ω
    · exact (hc ω).matrix_transpose
  have hBs (t : Bool) (ω : Ω) (x : Vec d) : symmPart (B t ω x) = ν • (1 : Mat d) := by
    cases t
    · exact hs ω x
    · change symmPart (matTranspose (b ω x)) = _
      rw [show symmPart (matTranspose (b ω x)) = symmPart (b ω x) by
        ext i k
        simp [symmPart, matTranspose, add_comm]]
      exact hs ω x
  have hBm (t : Bool) (x : Vec d) (hx : x ∈ U) : Measurable (fun ω ↦ B t ω x) := by
    cases t
    · exact hm x hx
    · exact Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦
        (measurable_pi_apply i).comp ((measurable_pi_apply k).comp (hm x hx))
  let A (t : Bool) (ω : Ω) : L := (continuous_memLp_cube (hBc t ω) z j).toLp (B t ω)
  have hAe (t : Bool) (ω : Ω) : (A t ω : CoeffField d) =ᵐ[μ] B t ω :=
    (continuous_memLp_cube (hBc t ω) z j).coeFn_toLp
  have hAm (t : Bool) : Measurable (A t) :=
    measurable_continuousFieldLp z j (B t) (hBc t) (hBm t)
  have hAell (t : Bool) (ω : Ω) : IsUniformlyElliptic U (A t ω) :=
    uniformlyElliptic_of_ae_eq (hAe t ω).symm
      (uniformlyElliptic_of_continuous_scalar_symm hU.2 hν (hBc t ω) (hBs t ω))
  let S (n : ℕ) := {ω | ∀ t, A t ω ∈ dirichletStratum U (n + 1)}
  have hj (n : ℕ) : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hS (n : ℕ) : MeasurableSet (S n) := by
    have he : S n = ⋂ t : Bool, (A t) ⁻¹' dirichletStratum U (n + 1) := by
      ext ω
      simp [S]
    rw [he]
    have hc' := ((dirichlet_map_borel hU).1 (n + 1) (hj n)).1
    exact MeasurableSet.iInter fun t ↦ hAm t hc'.measurableSet
  have hcover (ω : Ω) : ∃ n, ω ∈ S n := by
    obtain ⟨n₀, hn₀⟩ := atom_stratum_cover hU.2 hν (hBc false ω) (hBs false ω) (hAe false ω)
    obtain ⟨n₁, hn₁⟩ := atom_stratum_cover hU.2 hν (hBc true ω) (hBs true ω) (hAe true ω)
    have hmono {i k : ℕ} (h : i ≤ k) :
        dirichletStratum U (i + 1) ⊆ dirichletStratum U (k + 1) := by
      intro c hc
      change ∀ᵐ x ∂μ, _ at hc ⊢
      have h' : (i : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ h
      exact hc.mono fun _ hx ↦ ⟨hx.1.trans h', fun ξ ↦
        (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h') (vecNormSq_nonneg _)).trans (hx.2 ξ)⟩
    refine ⟨max n₀ n₁, fun t ↦ ?_⟩
    cases t
    · exact hmono (le_max_left _ _) hn₀
    · exact hmono (le_max_right _ _) hn₁
  apply measurable_of_countable_strata S hS hcover
  intro n
  let f := denseSeq H
  have hf : DenseRange f := denseRange_denseSeq H
  let G (t : Bool) (k : ℕ) (ω : S n) :=
    (harmonicExtensionGraph hU (A t ω.val) (hAell t ω.val) (f k)).val.2
  have hG (t : Bool) (k : ℕ) : @Measurable _ (HilbertVectorL2 U) _ (borel _) (G t k) :=
    measurable_harmonicGradient_on_stratum D (hj n) (fun ω : S n ↦ A t ω.val)
      ((hAm t).comp measurable_subtype_coe) (fun ω ↦ hAell t ω.val)
      (fun ω ↦ ω.property t) (f k)
  let s : PositiveScalar := ⟨σ, hσ⟩
  have hp (ω : S n) : homogenizationAtom U (b ω.val) σ = (2 * σ * ν)⁻¹ *
      ⨆ t : Bool, ⨆ k : ℕ, vecNormSq (atomFlux D σ (A t ω.val) (G t k ω)) /
        atomEnergy D (G t k ω) := by
    obtain ⟨Λ, hΛ⟩ := exists_isEllipticFieldOn_of_symmPart_eq_of_isCompact
      hU.1.measurableSet hU.2.isCompact_closure subset_closure hν (hs ω.val)
      ((hc ω.val).sub continuous_const).continuousOn
    have hmC (i k : Fin d) : AEStronglyMeasurable
        (fun x ↦ restrictCoeffField U (b ω.val) x i k) (volumeMeasureOn U) := by
      apply ((hc ω.val).matrix_elem i k).aestronglyMeasurable.congr
      exact ae_restrict_of_forall_mem hU.1.measurableSet fun x hx ↦
        congrArg (fun A : Mat d ↦ A i k) (restrictCoeffField_apply_of_mem (a := b ω.val) hx).symm
    let C : CoeffOn D := ⟨b ω.val, ν, Λ, hν, (hΛ.2 _ D.nonempty.some_mem).2.1,
      hmC, ae_restrict_of_forall_mem hU.1.measurableSet hΛ.2⟩
    exact homogenizationAtom_eq_iSup_harmonicExtension D C s hν
      (ae_of_all _ (hs ω.val)) (fun t ↦ A t ω.val) (fun t ↦ hAell t ω.val)
      (hAe false ω.val) (hAe true ω.val) (n + 1) (hj n) ω.property f hf

  change Measurable (fun ω : S n ↦ homogenizationAtom U (b ω.val) σ)
  rw [funext hp]
  refine (Measurable.iSup fun t ↦ Measurable.iSup fun k ↦ ?_).const_mul _
  exact measurable_atomRatio D σ (fun ω : S n ↦ A t ω.val) (G t k)
    ((hAm t).comp measurable_subtype_coe) (hG t k)

end
end AZCondensed.Model
