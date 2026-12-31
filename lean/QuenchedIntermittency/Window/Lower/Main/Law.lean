module

public import QuenchedIntermittency.Frozen.Defs.spatialAvg
public import QuenchedIntermittency.Lower.Cells.Far
public import QuenchedIntermittency.Window.Lower.Net.Points
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import Mathlib.Probability.IdentDistrib
import AnomalousScaling.Frozen.cube_isDomain
import IntermittentField.Genealogy.Descent.IndepN
import IntermittentField.Genealogy.Descent.Stationary
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Exponents.Quenched.Cells

/-! # The law of the local spatial averages in Proposition 6.3

The variables `Z_v` of `sections/04-window.tex:84` have the law of the spatial average
at scale `l' + 2` and are independent across the separated local windows.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Window

variable {d : ℕ}

/-- The average over the cells of a local window, with the cells written relative to its centre. -/
theorem qiwinlowB_local_average [NeZero d] {ν : ℝ} (hν : 0 < ν)
    {n lp : ℤ} (hn : n ≤ lp) (z : Fin d → ℤ) (p : ℝ) (ζ : Vec d) (ω : ℤ → ShellField d) :
    lowCellMoment hν (lp + 2) (latticePt lp z) n p (cube (latticePt lp z) lp) ω ζ =
      cellAvg (cellIndex d n lp) fun i ↦ Book.Ch02.vecNorm (matVecMul
        (cubeMatrix hν (lp + 2) (latticePt lp z) (cube (latticePt lp z + latticePt n i) n) ω) ζ) ^ p := by
  classical
  have hI := Weighted.finite_cellIndex_window (d := d) hn
  have hJ := lowCellsOf_finite hn z
  have hf : Function.Injective (fun i ↦ i + IntermittentField.dcScale n lp z) := add_left_injective _
  have ht : hJ.toFinset = hI.toFinset.image (fun i ↦ i + IntermittentField.dcScale n lp z) := by
    ext y
    simp only [Set.Finite.mem_toFinset, Finset.mem_image]
    rw [lowCellsOf_eq_image hn]
    rfl
  let f (i : Fin d → ℤ) := Book.Ch02.vecNorm (matVecMul
    (cubeMatrix hν (lp + 2) (latticePt lp z) (cube (latticePt n i) n) ω) ζ) ^ p
  let g (i : Fin d → ℤ) := Book.Ch02.vecNorm (matVecMul
    (cubeMatrix hν (lp + 2) (latticePt lp z) (cube (latticePt lp z + latticePt n i) n) ω) ζ) ^ p
  change cellAvg (lowCellsOf n lp z) (fun i ↦ f i.val) = cellAvg (cellIndex d n lp) (fun i ↦ g i.val)
  rw [quenched_cellAvg_eq hJ, quenched_cellAvg_eq hI, lowCellsOf_ncard hn, ht,
    Finset.sum_image (fun _ _ _ _ h ↦ hf h)]
  simp only [f, g, latticePt_add_lowShift hn]

private theorem qiwinlowB_measurable_average {S : Set (Fin d → ℤ)} [Finite S] {p : ℝ}
    (hp : 0 ≤ p) (ζ : Vec d) :
    Measurable fun B : S → Mat d ↦ cellAvg S fun i ↦
      Book.Ch02.vecNorm (matVecMul (B i) ζ) ^ p := by
  classical
  let : Fintype S := Fintype.ofFinite S
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  have h : Continuous fun B : Mat d ↦ Book.Ch02.vecNorm (matVecMul B ζ) := by
    unfold Book.Ch02.vecNorm matVecMul
    fun_prop
  exact (Finset.measurable_sum _ fun i _ ↦
    ((Real.continuous_rpow_const hp).measurable.comp h.measurable).comp
      (measurable_pi_apply i)).div_const _

/-- Each localized average (Z_v) has the law of the centered spatial average at scale
`lp + 2`, by the translation law for the full family of cell matrices. -/
theorem qiwinlowB_identDistrib_local (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {n lp : ℤ} (hn : n ≤ lp) (z : Fin d → ℤ) {p : ℝ} (hp : 0 ≤ p) (ζ : Vec d) :
    haveI := neZero_of_model M
    IdentDistrib
      (fun ω ↦ lowCellMoment M.nu_pos (lp + 2) (latticePt lp z) n p (cube (latticePt lp z) lp) ω ζ)
      (spatialAvg M p (lp + 2) n (by omega) ζ) M.P.toMeasure M.P.toMeasure := by
  let : NeZero d := neZero_of_model M
  let I := cellIndex d n lp
  let : Finite I := (Weighted.finite_cellIndex_window hn).to_subtype
  let c (i : I) : CubePair d := ⟨((0, lp + 2), (latticePt n i, n)), by
    have hi : (i : Fin d → ℤ) - 0 ∈ cellIndex d n (lp + 2 - 2) := by
      simpa only [sub_zero, add_sub_cancel_right] using i.2
    have hzero : latticePt n (0 : Fin d → ℤ) = 0 := by ext j; simp [latticePt]
    simpa only [hzero] using (gndesc_cell_subset (by omega) hi).2⟩
  let F (A : CubePair d → Mat d) := cellAvg I fun i ↦ Book.Ch02.vecNorm (matVecMul (A (c i)) ζ) ^ p
  have hF : Measurable F := (qiwinlowB_measurable_average hp ζ).comp
    (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
  have h := (gndesc_identDistrib_translate d hd cstar γ hcstar M hM hRot (latticePt lp z)).comp hF
  have hcenter : spatialAvg M p (lp + 2) n (by omega) ζ =
      fun ω ↦ cellAvg I fun i ↦ Book.Ch02.vecNorm (matVecMul
        (cubeMatrix M.nu_pos (lp + 2) 0 (cube (latticePt n i) n) ω) ζ) ^ p := by
    exact congrArg (fun k : ℤ ↦ fun ω ↦ cellAvg (cellIndex d n k) fun i ↦
      Book.Ch02.vecNorm (matVecMul (cubeMatrix M.nu_pos (lp + 2) 0 (cube (latticePt n i) n) ω) ζ) ^ p)
      (add_sub_cancel_right lp 2)
  rw [hcenter]
  simpa only [Function.comp_def, F, c, I, add_zero, qiwinlowB_local_average M.nu_pos hn] using h

/-- The (Z_v) are independent. The separation proved for the localization points is exactly
the finite-range condition for their families of cell matrices. -/
theorem qiwinlowB_iIndepFun_local (M : ABKModel d) {cstar γ : ℝ} (hM : IsShellModel M γ cstar)
    {n l lp : ℤ} (hn : n ≤ lp) (zQ uJ : Fin d → ℤ) {p : ℝ} (hp : 0 ≤ p) (ζ : Vec d) :
    haveI := neZero_of_model M
    iIndepFun (fun (z : qiwinlowA_points l lp zQ uJ) ω ↦
      lowCellMoment M.nu_pos (lp + 2) (latticePt lp z) n p (cube (latticePt lp z) lp) ω ζ)
      M.P.toMeasure := by
  let : NeZero d := neZero_of_model M
  let V := qiwinlowA_points l lp zQ uJ
  let I := cellIndex d n lp
  let : Finite I := (Weighted.finite_cellIndex_window hn).to_subtype
  let x (z : V) := latticePt lp z.val
  let Q (z : V) (i : I) := cube (x z + latticePt n i.val) n
  have hQ (z : V) (i : I) : Q z i ⊆ cube (x z) (lp + 2) := by
    have hi : (i : Fin d → ℤ) + IntermittentField.dcScale n lp z.val -
        IntermittentField.dcScale n lp z.val ∈ cellIndex d n (lp + 2 - 2) := by
      simpa only [add_sub_cancel_right] using i.2
    have hsub := (gndesc_cell_subset (show n + 2 ≤ lp + 2 by omega) hi).2
    rw [latticePt_add_lowShift hn, IntermittentField.latticePt_dcScale hn] at hsub
    exact hsub
  have hind := gndesc_iIndepFun_cubeMatrix M hM (lp + 2) x Q
    (fun z i ↦ (cube_isDomain (x z + latticePt n i) n).1.measurableSet) hQ
    (fun z z' hne ↦ qiwinlowA_points_separated z.2 z'.2 (fun h ↦ hne (Subtype.ext h)))
  simpa only [Function.comp_def, qiwinlowB_local_average M.nu_pos hn, Q, x, I, V]
    using hind.comp (fun _ (B : I → Mat d) ↦ cellAvg I fun i ↦
      Book.Ch02.vecNorm (matVecMul (B i) ζ) ^ p) (fun _ ↦ qiwinlowB_measurable_average hp ζ)

end QuenchedIntermittency.Window
