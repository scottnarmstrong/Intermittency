module

public import AZCondensed.Model.Meas.AtomMeasurable
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.neZero_of_model
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Homogenization.Geometry.TriadicCubeTranslation
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Ellipticity

/-! Local and joint measurability of the three fields in the restriction lemma. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.Annular
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Model

noncomputable section

variable {d : ℕ}

private theorem meas_descendant_subset (z : Vec d) (m : ℤ) (n : ℕ)
    (i : cellIndex d (m - (n : ℤ)) m) :
    cube (z + (3 : ℝ) ^ (m - (n : ℤ)) • fun k ↦ (i.val k : ℝ)) (m - (n : ℤ)) ⊆ cube z m := by
  let l := m - (n : ℤ)
  let P := latticeCube l i.val
  have hl : l ≤ (originCube d m).scale := by change l ≤ m; exact sub_le_self _ (Int.natCast_nonneg n)
  have hP : P ∈ descendantsAtScale (originCube d m) l := latticeCube_mem_descendantsAtScale hl i.property
  rw [descendantsAtScale_eq_descendantsAtDepth (originCube d m) hl] at hP
  have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hP
  let c : Vec d := (3 : ℝ) ^ l • fun k ↦ (i.val k : ℝ)
  have hc : triadicCubeShift P = c := by
    funext k
    exact mul_comm _ _
  have he : openCubeSet P = cube c l := by
    rw [openCubeSet_eq_translateSet_originCube_of_triadicCube, hc]
    ext x
    rw [mem_translateSet_iff_sub_mem, cube, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add, neg_add_eq_sub]
    rfl
  rw [he] at hsub
  change cube (z + c) l ⊆ cube z m
  intro x hx
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hx ⊢
  have hx' : x - z ∈ cube c l := by
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, sub_sub]
    exact hx
  exact hsub hx'

private theorem homogenizationError_sq (y : Vec d) (m : ℤ) {s : ℝ} (hs : 0 < s)
    (a : CoeffField d) (σ : ℝ) :
    homogenizationError y m s a σ ^ 2 = (1 - (3 : ℝ) ^ (-2 * s)) *
      ∑' n : ℕ, (3 : ℝ) ^ (-2 * s * (n : ℝ)) *
        ⨆ i : cellIndex d (m - (n : ℤ)) m,
          homogenizationAtom
            (cube (y + (3 : ℝ) ^ (m - (n : ℤ)) • fun k ↦ (i.val k : ℝ)) (m - (n : ℤ))) a σ := by
  unfold homogenizationError
  apply Real.sq_sqrt
  refine mul_nonneg (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by linarith))) (tsum_nonneg fun n ↦ mul_nonneg (by positivity) ?_)
  refine Real.iSup_nonneg fun i ↦ Real.sSup_nonneg ?_
  rintro r ⟨c, _, e, _, rfl⟩
  exact responseJ_nonneg _ _ _ _

private theorem measurable_local_fields [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : ABKModel d) (z : Vec d) (j L : ℤ) (b : Bool) (η : Ω → ℤ → ShellField d)
    (hm : ∀ x ∈ cube z j, Measurable (fun ω ↦ localCoefficient M.nu z j L b (η ω) x))
    (y : Vec d) (m : ℤ) (hsub : cube y m ⊆ cube z j) (ξ : Vec d) {σ s : ℝ}
    (hσ : 0 < σ) (hs : 0 < s) :
    let Q := cube z j
    let hQ : IsOpen Q ∧ Bornology.IsBounded Q := ⟨(cube_isDomain z j).1, (cube_isDomain z j).2.1⟩
    let a (ω : Ω) := localCoefficient M.nu z j L b (η ω)
    let A (ω : Ω) := (continuous_memLp_cube (localCoefficient_continuous M z j L b (η ω)) z j).toLp (a ω)
    let ha (ω : Ω) : IsUniformlyElliptic Q (A ω) := uniformlyElliptic_of_ae_eq
      (continuous_memLp_cube (localCoefficient_continuous M z j L b (η ω)) z j).coeFn_toLp.symm
      (uniformlyElliptic_of_continuous_scalar_symm hQ.2 M.nu_pos
        (localCoefficient_continuous M z j L b (η ω)) (symmPart_localCoefficient M z j L b (η ω)))
    @Measurable _ (h1GraphClosedSubmodule (U := Q)) _ (borel _)
      (fun ω ↦ solutionH1Graph hQ (ξ, 0, ⟨A ω, ha ω⟩)) ∧
    Measurable (fun ω ↦ homogenizationAtom (cube y m) (a ω) σ) ∧
    Measurable (fun ω ↦ homogenizationError y m s (a ω) σ) := by
  intro Q hQ a A ha
  have hc := fun ω ↦ localCoefficient_continuous M z j L b (η ω)
  have hsymm := fun ω ↦ symmPart_localCoefficient M z j L b (η ω)
  have hA := measurable_continuousFieldLp z j a hc hm
  refine ⟨measurable_solutionGraph_of_coeff hQ A ha hA ξ,
    measurable_homogenizationAtom_of_coeff y m M.nu_pos hσ a hc hsymm (fun x hx ↦ hm x (hsub hx)), ?_⟩
  have hterm (n : ℕ) : Measurable (fun ω ↦
      ⨆ i : cellIndex d (m - (n : ℤ)) m,
        homogenizationAtom
          (cube (y + (3 : ℝ) ^ (m - (n : ℤ)) • fun k ↦ (i.val k : ℝ)) (m - (n : ℤ))) (a ω) σ) := by
    refine Measurable.iSup fun i ↦ ?_
    exact measurable_homogenizationAtom_of_coeff _ _ M.nu_pos hσ a hc hsymm
      (fun x hx ↦ hm x (hsub (meas_descendant_subset y m n i hx)))
  have hmE := ((Measurable.tsum (L := SummationFilter.unconditional ℕ) fun (n : ℕ) ↦ (hterm n).const_mul
    ((3 : ℝ) ^ (-2 * s * (n : ℝ)))).const_mul (1 - (3 : ℝ) ^ (-2 * s))).sqrt
  have he (ω : Ω) : homogenizationError y m s (a ω) σ =
      Real.sqrt (homogenizationError y m s (a ω) σ ^ 2) :=
    (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
  simp_rw [homogenizationError_sq y m hs] at he
  rw [funext he]
  exact hmE

private theorem measurable_prod_subtype_comp {X Y Z W : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
    {s : Set Z} {f : X × Y × Z → W} (hf : Measurable f) :
    Measurable (fun p : X × Y × s ↦ f (p.1, p.2.1, p.2.2.val)) := by
  let g : X × Y × s → X × Y × Z := Prod.map id (Prod.map id Subtype.val)
  have hg : Measurable g := measurable_id.prodMap (measurable_id.prodMap measurable_subtype_coe)
  exact hf.comp hg

/-- Lemma 3.4 (joint fields). The Dirichlet solution, the atom and the multiscale error are Borel,
are measurable in the completed local restriction, and are jointly Borel after pulling the shells
back by a rigid motion. -/
theorem measurable_restricted_fields (M : ABKModel d) (z : Vec d) (j L : ℤ)
    (b : Bool) (ξ : Vec d) {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (y : Vec d) (m : ℤ) (hsub : cube y m ⊆ cube z j) :
    letI : NeZero d := neZero_of_model M
    let Q := cube z j
    let hQ : IsOpen Q ∧ Bornology.IsBounded Q := ⟨(cube_isDomain z j).1, (cube_isDomain z j).2.1⟩
    let a := localCoefficient M.nu z j L b
    let A (ω : ℤ → ShellField d) :=
      (continuous_memLp_cube (localCoefficient_continuous M z j L b ω) z j).toLp (a ω)
    let ha (ω : ℤ → ShellField d) : IsUniformlyElliptic Q (A ω) := uniformlyElliptic_of_ae_eq
      (continuous_memLp_cube (localCoefficient_continuous M z j L b ω) z j).coeFn_toLp.symm
      (uniformlyElliptic_of_continuous_scalar_symm hQ.2 M.nu_pos
        (localCoefficient_continuous M z j L b ω) (symmPart_localCoefficient M z j L b ω))
    let S (ω : ℤ → ShellField d) := solutionH1Graph hQ (ξ, 0, ⟨A ω, ha ω⟩)
    let J (ω : ℤ → ShellField d) := homogenizationAtom (cube y m) (a ω) σ
    let E (ω : ℤ → ShellField d) := homogenizationError y m s (a ω) σ
    let P (p : (ℤ → ShellField d) × Vec d × Matrix.orthogonalGroup (Fin d) ℝ) :=
      pullbackShells p.2.2.val p.2.1 p.1
    (@Measurable _ (h1GraphClosedSubmodule (U := Q)) _ (borel _) S ∧ Measurable J ∧ Measurable E) ∧
    (@Measurable _ (h1GraphClosedSubmodule (U := Q)) (localShellSigma M L Q) (borel _) S ∧
      @Measurable _ _ (localShellSigma M L Q) _ J ∧ @Measurable _ _ (localShellSigma M L Q) _ E) ∧
    (@Measurable _ (h1GraphClosedSubmodule (U := Q)) _ (borel _) (S ∘ P) ∧
      Measurable (J ∘ P) ∧ Measurable (E ∘ P)) := by
  intro Q hQ a A ha S J E P
  let hD : NeZero d := neZero_of_model M
  have h₁ := measurable_local_fields M z j L b id
    (fun x _ ↦ measurable_localCoefficient_eval M z j L b x) y m hsub ξ hσ hs
  have h₂ := @measurable_local_fields d hD _ (localShellSigma M L Q) M z j L b id
    (measurable_localCoefficient_eval_restrict M z j L b) y m hsub ξ σ s hσ hs
  have hP : Measurable P :=
    measurable_prod_subtype_comp (s := (Matrix.orthogonalGroup (Fin d) ℝ : Set (Mat d)))
      measurable_pullbackShells
  refine ⟨h₁, h₂, ?_⟩
  exact ⟨h₁.1.comp hP, h₁.2.1.comp hP, h₁.2.2.comp hP⟩

end
end AZCondensed.Model
