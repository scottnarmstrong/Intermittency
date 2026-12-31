module

public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section3.Cutoff.Control
import AnomalousScaling.Block.Block.Resample
import AnomalousScaling.FirstOrder.OneShellA.Moments
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.LocalStability.Defs.Field

/-!
# The fields of Step 3 and the measurability of the good event

AZ proof of Proposition `p.oneshell`(b), Step 3 (`sections/13-first-order.tex:340`). A sample is
`p = (ω, j', j'')`, the shells and two copies of the shell `k`. The four fields of the step are
`a_m, a'_m, a''_m` on `□_m` and `a_L` on `W_z`; `Ω_k` is their good event. The event and `ς` are
measurable, for any finite family of fields with measurable errors.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-! ### Measurability of the good event and of `ς` -/

section Meas

variable [NeZero d] {ι α : Type*} [Finite ι] [MeasurableSpace α] {s σ : ℝ} {L' : ℤ} {x : ι → Vec d}
  {mV : ι → ℤ} {η : α → ι → CoeffField d}

omit [NeZero d] in
private theorem os3_finite_index (L' : ℤ) (x : ι → Vec d) (mV : ι → ℤ) (l : ℤ) :
    Finite {p : ι × Vec d // IsFoLatticeCube L' (x p.1) (mV p.1) p.2 l} := by
  have h : ∀ i, {y : Vec d | IsFoLatticeCube L' (x i) (mV i) y l}.Finite := fun i ↦
    (((finite_ncard_foLatticeCube L' (x i) (mV i)).1.image Prod.fst)).subset
      fun y hy ↦ ⟨(y, l), hy, rfl⟩
  exact ((Set.finite_iUnion fun i ↦ (h i).image (Prod.mk i)).subset fun p hp ↦
    Set.mem_iUnion.2 ⟨p.1, p.2, hp, rfl⟩ :
    {p : ι × Vec d | IsFoLatticeCube L' (x p.1) (mV p.1) p.2 l}.Finite).to_subtype

/-- The good event `Ω` of a finite family of fields with measurable errors is measurable. -/
theorem measurableSet_isFoGood
    (h : ∀ i y l, Measurable fun a ↦ foError (s / 8) σ y l (η a i)) (δ : ℝ) :
    MeasurableSet {a | IsFoGood s σ L' δ x mV (η a)} := by
  have e : {a | IsFoGood s σ L' δ x mV (η a)} = ⋂ i, ⋂ l,
      ⋂ p : {p : ι × Vec d // IsFoLatticeCube L' (x p.1) (mV p.1) p.2 l},
        {a | p.1.1 = i → foError (s / 8) σ p.1.2 l (η a i) ≤ δ} := by
    ext a
    simp only [IsFoGood, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ha i l ⟨⟨i', y⟩, hp⟩ rfl
      exact ha i' y l hp
    · exact fun ha i y l hy ↦ ha i l ⟨(i, y), hy⟩ rfl
  rw [e]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun l ↦ ?_
  have := os3_finite_index L' x mV l
  refine MeasurableSet.iInter fun p ↦ ?_
  by_cases hp : p.1.1 = i
  · simp only [hp, forall_const]
    exact measurableSet_le (h i _ _) measurable_const
  · simp only [hp, false_implies, Set.ofPred_true, MeasurableSet.univ]

/-- `ς` is measurable. -/
theorem measurable_foSigma
    (h : ∀ i y l, Measurable fun a ↦ foError (s / 8) σ y l (η a i)) (m : ℤ) :
    Measurable fun a ↦ foSigma s σ L' m x mV (η a) := by
  refine Finset.measurable_fun_sum _ fun l _ ↦ ?_
  have := os3_finite_index L' x mV l
  exact Measurable.iSup fun p ↦ h _ _ _

end Meas

/-! ### The fields -/

/-- The fields `a_m, a'_m, a''_m` and `a_L` of the sample `p = (ω, j', j'')`. -/
@[expose] noncomputable def os3Eta (M : ABKModel d) (L m k : ℤ)
    (p : (ℤ → ShellField d) × ShellField d × ShellField d) : Fin 4 → CoeffField d :=
  ![(coeffField M.nu m p.1).toFun, (coeffField M.nu m (Function.update p.1 k p.2.1)).toFun,
    (coeffField M.nu m (Function.update p.1 k p.2.2)).toFun, (coeffField M.nu L p.1).toFun]

theorem os3Eta_elliptic [NeZero d] (M : ABKModel d) (L m k : ℤ)
    (p : (ℤ → ShellField d) × ShellField d × ShellField d) (i : Fin 4) {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) : IsUniformlyElliptic U (os3Eta M L m k p i) := by
  fin_cases i <;> exact coeffField_isUniformlyElliptic M.nu_pos _ _ hU

theorem os3Eta_symmPart (M : ABKModel d) (L m k : ℤ)
    (p : (ℤ → ShellField d) × ShellField d × ShellField d) (i : Fin 4) (y : Vec d) :
    symmPart (os3Eta M L m k p i y) = M.nu • (1 : Mat d) := by
  fin_cases i <;> exact osa_symmPart_coeffField M.nu _ _ y

theorem os3_measurable_foError [NeZero d] (M : ABKModel d) (L m k : ℤ) {t σ : ℝ} (ht : 0 < t)
    (hσ : 0 < σ) (i : Fin 4) (y : Vec d) (l : ℤ) :
    Measurable fun p ↦ foError t σ y l (os3Eta M L m k p i) := by
  have h : ∀ n, Measurable fun ω ↦ foError t σ y l (coeffField M.nu n ω).toFun := fun n ↦
    osa_measurable_foError M n y l ht hσ
  have h1 : Measurable fun p : (ℤ → ShellField d) × ShellField d × ShellField d ↦
      Function.update p.1 k p.2.1 :=
    (measurable_update' (a := k)).comp (measurable_fst.prodMk measurable_snd.fst)
  have h2 : Measurable fun p : (ℤ → ShellField d) × ShellField d × ShellField d ↦
      Function.update p.1 k p.2.2 :=
    (measurable_update' (a := k)).comp (measurable_fst.prodMk measurable_snd.snd)
  fin_cases i
  exacts [(h m).comp measurable_fst, (h m).comp h1, (h m).comp h2, (h L).comp measurable_fst]

/-- A shell above the cutoff does not enter the field. -/
theorem os3_coeffField_update_of_lt (ν : ℝ) {ω : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω) {l k : ℤ} (hlk : l < k) (j : ShellField d) (x : Vec d) :
    coeffField ν l (Function.update ω k j) x = coeffField ν l ω x := by
  classical
  have hω' : Cutoff.LowerTailGood (Function.update ω k j) :=
    AnomalousScaling.Block.blk_lowerTailGood_update hω k j
  simp only [coeffField, dite_eq_left hω, dite_eq_left hω', Cutoff.coefficientCutoff_apply]
  refine congrArg _ ?_
  ext a b
  rw [Cutoff.cutoff_apply_entry, Cutoff.cutoff_apply_entry]
  refine tsum_congr fun r ↦ ?_
  change Function.update ω k j (l - r) x a b = ω (l - r) x a b
  rw [Function.update_of_ne (by omega)]

/-- `a_m - a'_m = j_k - j'_k`: the change of the field under the change of the shell `k ≤ m`. -/
theorem os3_coeffField_update (ν : ℝ) {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω)
    {m k : ℤ} (hkm : k ≤ m) (j j' : ShellField d) (x : Vec d) :
    coeffField ν m (Function.update ω k j) x =
      coeffField ν m (Function.update ω k j') x + (j x - j' x) := by
  have h : ∀ i : ShellField d, coeffField ν m (Function.update ω k i) x =
      coeffField ν (k - 1) ω x + (i x + ∑ r ∈ (Finset.Ioc (k - 1) m).erase k, ω r x) :=
    fun i ↦ by
      have h1 := AnomalousScaling.LocalStability.coeffField_sub_coeffField (ν := ν) (x := x)
        (AnomalousScaling.Block.blk_lowerTailGood_update hω k i) (show k - 1 ≤ m by omega)
      have hk : k ∈ Finset.Ioc (k - 1) m := Finset.mem_Ioc.2 ⟨by omega, hkm⟩
      rw [os3_coeffField_update_of_lt ν hω (show k - 1 < k by omega), ← Finset.add_sum_erase _ _ hk,
        Function.update_self] at h1
      rw [sub_eq_iff_eq_add'] at h1
      rw [h1]
      refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun r hr ↦ ?_))
      rw [Function.update_of_ne (Finset.mem_erase.1 hr).1]
  rw [h j, h j']
  abel

/-- The two relations between the fields on `□_m`. -/
theorem os3Eta_shell (M : ABKModel d) {L m k : ℤ} (hkm : k ≤ m)
    {p : (ℤ → ShellField d) × ShellField d × ShellField d} (hp : Cutoff.LowerTailGood p.1) :
    (∀ y, os3Eta M L m k p 0 y = os3Eta M L m k p 1 y + (p.1 k y - p.2.1 y)) ∧
      ∀ y, os3Eta M L m k p 1 y = os3Eta M L m k p 2 y + (p.2.1 y - p.2.2 y) := by
  refine ⟨fun y ↦ ?_, fun y ↦ os3_coeffField_update M.nu hp hkm _ _ y⟩
  have h := os3_coeffField_update M.nu hp hkm (p.1 k) p.2.1 y
  rwa [Function.update_eq_self] at h

end AnomalousScaling.FirstOrder
