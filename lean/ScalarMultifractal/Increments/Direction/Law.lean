module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import IntermittentField.Frozen.Defs.cubeMatrix
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import QuenchedIntermittency.Frozen.Defs.lowCellMoment
public import QuenchedIntermittency.Lower.Cells.Index
public import QuenchedIntermittency.Window.Lower.Net.Points
import AnomalousScaling.Frozen.cube_isDomain
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.IndepN
import IntermittentField.Genealogy.Descent.Stationary

/-! # The local averages of the moments in one direction

`sections/11-increments.tex:47-54` (proof of Proposition 11.2, Steps 2 and 3): the averages `Z_y` of
`|e · 𝔹 ζ|^p` over the cells of the local windows are independent and identically distributed, and their
second moments are at most those of the averages of `|𝔹 ζ|^p`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency

namespace ScalarMultifractal

variable {d : ℕ}

/-- The average of `|e · 𝔹_{V,Q} ζ|^p`, `V = x + □_s`, over the cells `Q = 3^n y + □_n`, `y ∈ S`. -/
@[expose] noncomputable def dirCellMoment [NeZero d] {ν : ℝ} (hν : 0 < ν) (s : ℤ) (x : Vec d) (n : ℤ) (p : ℝ)
    (S : Set (Fin d → ℤ)) (e ζ : Vec d) (ω : ℤ → ShellField d) : ℝ :=
  cellAvg S fun y ↦ |vecDot e (matVecMul (cubeMatrix hν s x (cube (latticePt n y) n) ω) ζ)| ^ p

/-- A cell average of nonnegative terms is nonnegative. -/
theorem dirCellMoment_nonneg [NeZero d] {ν : ℝ} (hν : 0 < ν) (s : ℤ) (x : Vec d) (n : ℤ) (p : ℝ)
    (S : Set (Fin d → ℤ)) (e ζ : Vec d) (ω : ℤ → ShellField d) : 0 ≤ dirCellMoment hν s x n p S e ζ ω :=
  div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)

/-- The moment in one direction is at most the moment of the norm. -/
theorem dirCellMoment_le_lowCellMoment [NeZero d] {ν : ℝ} (hν : 0 < ν) (s : ℤ) (x : Vec d) {n k : ℤ}
    (hn : n ≤ k) (z : Fin d → ℤ) {p : ℝ} (hp : 0 ≤ p) {e : Vec d} (he : Book.Ch02.vecNorm e = 1) (ζ : Vec d)
    (ω : ℤ → ShellField d) : dirCellMoment hν s x n p (lowCellsOf n k z) e ζ ω ≤
      lowCellMoment hν s x n p (cube (latticePt k z) k) ω ζ := by
  let : Fintype (lowCellsOf n k z) := (lowCellsOf_finite hn z).fintype
  change cellAvg (lowCellsOf n k z) _ ≤ cellAvg (lowCellsOf n k z) _
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hp)
    (Nat.cast_nonneg _)
  simpa only [he, one_mul] using Book.Ch02.abs_vecDot_le_vecNorm_mul_vecNorm e _

/-- The functional of the matrices of the cells of one window. -/
private noncomputable def arrayMoment (S : Set (Fin d → ℤ)) (p : ℝ) (e ζ : Vec d) (B : S → Mat d) : ℝ :=
  cellAvg S fun i ↦ |vecDot e (matVecMul (B i) ζ)| ^ p

private theorem measurable_arrayMoment {S : Set (Fin d → ℤ)} (hS : S.Finite) (p : ℝ) (e ζ : Vec d) :
    Measurable (arrayMoment S p e ζ) := by
  let : Fintype S := hS.fintype
  have h : Continuous fun B : Mat d ↦ vecDot e (matVecMul B ζ) := by
    unfold vecDot matVecMul
    fun_prop
  unfold arrayMoment cellAvg
  simp only [finsum_eq_sum_of_fintype]
  exact (Finset.measurable_sum _ fun i _ ↦
    (h.measurable.comp (measurable_pi_apply i)).norm.pow_const p).div_const _

/-- The cells of a local window, written relative to its centre. -/
private theorem dirCellMoment_eq_arrayMoment [NeZero d] {ν : ℝ} (hν : 0 < ν) {n k : ℤ} (hn : n ≤ k) (s : ℤ)
    (z : Fin d → ℤ) (p : ℝ) (e ζ : Vec d) (ω : ℤ → ShellField d) :
    dirCellMoment hν s (latticePt k z) n p (lowCellsOf n k z) e ζ ω =
      arrayMoment (cellIndex d n k) p e ζ fun i ↦
        cubeMatrix hν s (latticePt k z) (cube (latticePt k z + latticePt n i) n) ω := by
  have hinj : Function.Injective fun i ↦ i + IntermittentField.dcScale n k z := add_left_injective _
  let f (y : Fin d → ℤ) : ℝ :=
    |vecDot e (matVecMul (cubeMatrix hν s (latticePt k z) (cube (latticePt n y) n) ω) ζ)| ^ p
  change (∑ᶠ y : lowCellsOf n k z, f y) / (Nat.card (lowCellsOf n k z) : ℝ) = _
  rw [finsum_set_coe_eq_finsum_mem, lowCellsOf_eq_image hn, finsum_mem_image hinj.injOn,
    Nat.card_image_of_injective hinj]
  simp only [arrayMoment, cellAvg, f, latticePt_add_lowShift hn]
  rw [finsum_set_coe_eq_finsum_mem (f := fun y ↦ |vecDot e (matVecMul
    (cubeMatrix hν s (latticePt k z) (cube (latticePt k z + latticePt n y) n) ω) ζ)| ^ p)]

private theorem cell_subset {n k : ℤ} (hn : n ≤ k) (z : Fin d → ℤ) (i : cellIndex d n k) :
    cube (latticePt k z + latticePt n i) n ⊆ cube (latticePt k z) (k + 2) := by
  have hi : (i : Fin d → ℤ) + IntermittentField.dcScale n k z - IntermittentField.dcScale n k z ∈
      cellIndex d n (k + 2 - 2) := by
    simpa only [add_sub_cancel_right] using i.2
  simpa only [latticePt_add_lowShift hn, IntermittentField.latticePt_dcScale hn] using
    (gndesc_cell_subset (show n + 2 ≤ k + 2 by omega) hi).2

/-- The local averages have the law of the centred one. -/
theorem identDistrib_dirCellMoment [NeZero d] (hd : 2 ≤ d) {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) {n k : ℤ} (hn : n ≤ k)
    (z : Fin d → ℤ) (p : ℝ) (e ζ : Vec d) :
    IdentDistrib (dirCellMoment M.nu_pos (k + 2) (latticePt k z) n p (lowCellsOf n k z) e ζ)
      (dirCellMoment M.nu_pos (k + 2) 0 n p (cellIndex d n k) e ζ) M.P.toMeasure M.P.toMeasure := by
  have h0 : latticePt k (0 : Fin d → ℤ) = 0 := by ext; simp [latticePt]
  let c (i : cellIndex d n k) : CubePair d := ⟨((0, k + 2), (latticePt n i, n)), by
    simpa only [h0, zero_add] using cell_subset hn 0 i⟩
  have h := (gndesc_identDistrib_translate d hd cstar γ hcstar M hM hR (latticePt k z)).comp
    ((measurable_arrayMoment (Weighted.finite_cellIndex_window hn) p e ζ).comp
      (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (c i)))
  convert h using 1
  · funext ω
    simp only [dirCellMoment_eq_arrayMoment M.nu_pos hn, Function.comp_apply, c, add_zero]
  · rfl

/-- The local averages at the localization points are independent. -/
theorem iIndepFun_dirCellMoment [NeZero d] (M : ABKModel d) {cstar γ : ℝ} (hM : IsShellModel M γ cstar)
    {n k l : ℤ} (hn : n ≤ k) (zQ uJ : Fin d → ℤ) (p : ℝ) (e ζ : Vec d) :
    iIndepFun (fun z : qiwinlowA_points l k zQ uJ ↦
      dirCellMoment M.nu_pos (k + 2) (latticePt k z) n p (lowCellsOf n k z) e ζ) M.P.toMeasure := by
  have h := gndesc_iIndepFun_cubeMatrix M hM (k + 2) (fun z : qiwinlowA_points l k zQ uJ ↦ latticePt k z)
    (fun z (i : cellIndex d n k) ↦ cube (latticePt k z + latticePt n i) n)
    (fun _ _ ↦ (cube_isDomain _ _).1.measurableSet) (fun z i ↦ cell_subset hn z i)
    (fun z z' hne ↦ qiwinlowA_points_separated z.2 z'.2 fun h ↦ hne (Subtype.ext h))
  convert h.comp (fun _ ↦ arrayMoment (cellIndex d n k) p e ζ)
    fun _ ↦ measurable_arrayMoment (Weighted.finite_cellIndex_window hn) p e ζ using 2 with z
  funext ω
  exact dirCellMoment_eq_arrayMoment M.nu_pos hn _ _ p e ζ ω

/-- The first two moments of the local averages. -/
theorem dirCellMoment_moments [NeZero d] (hd : 2 ≤ d) {cstar γ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) {n k : ℤ} (hn : n ≤ k)
    (z : Fin d → ℤ) {p : ℝ} (hp : 0 ≤ p) {e : Vec d} (he : Book.Ch02.vecNorm e = 1) (ζ : Vec d) {B : ℝ}
    (hZ : MemLp (fun ω ↦ lowCellMoment M.nu_pos (k + 2) (latticePt k z) n p (cube (latticePt k z) k) ω ζ) 2
      M.P.toMeasure)
    (hB : ∫ ω, lowCellMoment M.nu_pos (k + 2) (latticePt k z) n p (cube (latticePt k z) k) ω ζ ^ 2
      ∂M.P.toMeasure ≤ B) :
    MemLp (dirCellMoment M.nu_pos (k + 2) (latticePt k z) n p (lowCellsOf n k z) e ζ) 2 M.P.toMeasure ∧
    ∫ ω, dirCellMoment M.nu_pos (k + 2) (latticePt k z) n p (lowCellsOf n k z) e ζ ω ∂M.P.toMeasure =
      ∫ ω, dirCellMoment M.nu_pos (k + 2) 0 n p (cellIndex d n k) e ζ ω ∂M.P.toMeasure ∧
    ∫ ω, dirCellMoment M.nu_pos (k + 2) (latticePt k z) n p (lowCellsOf n k z) e ζ ω ^ 2 ∂M.P.toMeasure ≤
      B := by
  have hid := identDistrib_dirCellMoment hd hcstar M hM hR hn z p e ζ
  have hle := dirCellMoment_le_lowCellMoment M.nu_pos (k + 2) (latticePt k z) hn z hp he ζ
  have h0 := dirCellMoment_nonneg M.nu_pos (k + 2) (latticePt k z) n p (lowCellsOf n k z) e ζ
  have hL : MemLp (dirCellMoment M.nu_pos (k + 2) (latticePt k z) n p (lowCellsOf n k z) e ζ) 2
      M.P.toMeasure := hZ.mono hid.aemeasurable_fst.aestronglyMeasurable (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (h0 ω)]
    exact (hle ω).trans (le_abs_self _))
  exact ⟨hL, hid.integral_eq, (integral_mono hL.integrable_sq hZ.integrable_sq fun ω ↦
    pow_le_pow_left₀ (h0 ω) (hle ω) 2).trans hB⟩

end ScalarMultifractal
