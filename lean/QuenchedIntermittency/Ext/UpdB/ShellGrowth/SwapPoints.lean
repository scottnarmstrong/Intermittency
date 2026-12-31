module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.Direction
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldSmooth
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldShot
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Mathlib.Analysis.Matrix.Normed
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldLaplacian
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldTail

/-! # The shell of a configuration with new points in an empty box

Section 12 of Theorem `t.bs.laplace`(b) (`sections/13-bshells.tex:124-163`), in the form with removed noise.
`d` heavy points are put into the unit cell at the origin, and the other cells of the box `[-2,2)^d` are
empty. If the points are close to the origin and the sizes of their marks sum to at most one, the clip is not
active on them, and no other point is seen near them. So the shell is the one without the box plus
`A amp Δφ * ∑_p β(· - x_p) E_p` (`bumpShell_swap`).

The profile `f` of `exists_bump_direction` has the same form
(`entryLaplacian_bumpPotential_smoothProfile`). -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-! ## The field of finitely many marked points -/

/-- The field `∑_p β(y - x_p) E_p` of the marked points `(x_p, E_p)`. -/
@[expose] noncomputable def pointField (q : Fin d → Vec d × Mat d) (y : Vec d) : Mat d :=
  fun a b ↦ ∑ p, spreadKernel (y - (q p).1) * (q p).2 a b

/-- The marked points with the skew parts of the marks. -/
@[expose] noncomputable def skewMarks (q : Fin d → Vec d × Mat d) : Fin d → Vec d × Mat d :=
  fun p ↦ ((q p).1, skewPart (q p).2)

theorem continuous_pointField (q : Fin d → Vec d × Mat d) (a b : Fin d) :
    Continuous fun y ↦ pointField q y a b :=
  continuous_finsetSum _ fun _ _ ↦
    (continuous_spreadKernel.comp (continuous_id.sub continuous_const)).mul continuous_const

theorem skewPart_pointField (q : Fin d → Vec d × Mat d) (y : Vec d) :
    skewPart (pointField q y) = pointField (skewMarks q) y := by
  funext a b
  simp only [skewPart, pointField, skewMarks, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

open scoped Matrix.Norms.Frobenius in
private theorem frobeniusNorm_eq (B : Mat d) : matrixFrobeniusNorm B = ‖B‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, matrixFrobeniusNorm, matrixFrobeniusNormSq]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.Frobenius in
theorem matrixFrobeniusNorm_pointField_le (q : Fin d → Vec d × Mat d) (y : Vec d) :
    matrixFrobeniusNorm (pointField q y) ≤ ∑ p, matrixFrobeniusNorm (q p).2 := by
  have h : pointField q y = ∑ p, spreadKernel (y - (q p).1) • (q p).2 := by
    funext a b
    simp only [pointField, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h, frobeniusNorm_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [← frobeniusNorm_eq, matrixFrobeniusNorm_smul, abs_of_nonneg (spreadKernel_nonneg _)]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (spreadKernel_le_one _)

/-- The field vanishes at distance at least `1/10` from the points. -/
theorem pointField_eq_zero {q : Fin d → Vec d × Mat d} {y : Vec d}
    (h : ∀ p, 1 / 10 ≤ ‖y - (q p).1‖) : pointField q y = 0 := by
  funext a b
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [spreadKernel_eq_zero ((h p).trans (ShellField.norm_vec_le_vecNorm _)), zero_mul]

/-- The clip does nothing to heavy points whose skew part has size at most one. -/
private theorem clipPair_heavy (amp : ℝ) {H : Fin 2 → Mat d} (h0 : H 0 = 0)
    (h1 : matrixFrobeniusNorm (skewPart (H 1)) ≤ 1) : clipPair amp H = amp • skewPart (H 1) := by
  rw [clipPair, h0, skewPart_zero, clip_zero, zero_add, clip_eq_self h1]

/-! ## The profile -/

/-- The profile made of the potential `∑_p φ̃(· - z_p) E_p` is the convolution of `Δφ` with the field
of the marked points `(z_p, E_p)`. -/
theorem entryLaplacian_bumpPotential_smoothProfile {z : Fin d → Vec d} {E : Fin d → Mat d}
    (hE : ∀ p a b, E p a b = -E p b a) (hsum : ∑ p, matrixFrobeniusNorm (E p) ≤ 1) (x : Vec d)
    (a b : Fin d) :
    entryLaplacian (bumpPotential smoothProfile z E) x a b =
      mollify lapKernel (fun y ↦ pointField (fun p ↦ (z p, E p)) y a b) x := by
  set q : Fin d → Vec d × Mat d := fun p ↦ (z p, E p)
  have hc : Continuous fun y ↦ (![0, pointField q y] : Fin 2 → Mat d) := by
    refine continuous_pi fun s ↦ ?_
    fin_cases s
    · exact continuous_const
    · exact continuous_matrix fun a b ↦ continuous_pointField q a b
  let H : NoiseField d := ⟨_, hc⟩
  have hskew (y : Vec d) : skewPart (pointField q y) = pointField q y := by
    have hq : skewMarks q = q := funext fun p ↦ Prod.ext rfl (skewPart_eq_self (hE p))
    rw [skewPart_pointField, hq]
  have hentry (a b : Fin d) : clipEntry 1 H a b = fun y ↦ pointField q y a b := by
    funext y
    have h1 : skewPart (H.1 y 1) = pointField q y := hskew y
    rw [clipEntry, clipPair_heavy 1 rfl
      (h1 ▸ (matrixFrobeniusNorm_pointField_le q y).trans hsum), h1, one_smul]
  have hpot : (fun y ↦ clipPotential 1 1 H y a b) =
      fun y ↦ bumpPotential smoothProfile z E y a b := by
    funext y
    rw [clipPotential, one_mul, hentry, mollify, bumpPotential]
    simp only [pointField, Finset.mul_sum]
    rw [integral_finsetSum _ fun p _ ↦ ?_]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [← mul_assoc, sub_right_comm y _ (q p).1]
      exact integral_mul_const _ _
    · exact integrable_mollify contDiff_bumpKernel.continuous hasCompactSupport_bumpKernel
        ((continuous_spreadKernel.comp (continuous_id.sub continuous_const)).mul continuous_const) y
  have h := clipShell_eq_laplacian 1 1 H x a b
  rw [clipShell_apply, one_mul, hentry, hpot] at h
  exact h.symm

/-! ## The swap -/

/-- The cell `[0,1)^d` of the heavy points. -/
@[expose] def swapCell (d : ℕ) : Fin 2 × (Fin d → ℤ) := (1, 0)

theorem swapCell_mem (d : ℕ) : swapCell d ∈ boxCells d :=
  Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun _ ↦ by simp [swapCell]⟩

/-- The first `d` marked points of the cell of the heavy points. -/
@[expose] noncomputable def swapPoints (η : ShotConfig d) : Fin d → Vec d × Mat d :=
  fun p ↦ (cellPoint (swapCell d) ((η (swapCell d)).2 p)).2

/-- The noise is the one without the box plus the field of the new points. -/
private theorem shotField_swap {η : ShotConfig d} (h1 : (η (swapCell d)).1 = d)
    (h0 : ∀ c ∈ boxCells d, c ≠ swapCell d → (η c).1 = 0) (y : Vec d) (s : Fin 2) (a b : Fin d) :
    (shotField η).1 y s a b = (shotField (removeBox η)).1 y s a b +
      if s = 1 then pointField (swapPoints η) y a b else 0 := by
  classical
  obtain ⟨t, ht⟩ := (cellFinite_shotEntry (y, s, a, b)).exists_finset
  have ht' : ∀ c ∉ t ∪ boxCells d, ∀ u, shotEntry (y, s, a, b) (cellPoint c u) = 0 :=
    fun c hc ↦ ht c fun h ↦ hc (Finset.mem_union_left _ h)
  have hsub : boxCells d ⊆ t ∪ boxCells d := Finset.subset_union_right
  rw [shotField_apply, shotField_apply, pointSum_eq_sum ht', pointSum_eq_sum ht',
    ← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub (f := fun c ↦
      ∑ i ∈ Finset.range (removeBox η c).1, shotEntry (y, s, a, b) (cellPoint c ((removeBox η c).2 i))),
    Finset.sum_eq_zero (s := boxCells d) (f := fun c ↦
      ∑ i ∈ Finset.range (removeBox η c).1, shotEntry (y, s, a, b) (cellPoint c ((removeBox η c).2 i)))
      fun c hc ↦ by
        rw [removeBox, removeCells_fst_of_mem (Finset.mem_coe.2 hc), Finset.range_zero,
          Finset.sum_empty], add_zero,
    Finset.sum_eq_single_of_mem (swapCell d) (swapCell_mem d) fun c hc hne ↦ by
      rw [h0 c hc hne, Finset.range_zero, Finset.sum_empty]]
  congr 1
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hb : removeBox η c = η c :=
      removeCells_of_notMem (fun h ↦ (Finset.mem_sdiff.1 hc).2 (Finset.mem_coe.1 h)) η
    rw [hb]
  · rw [h1, Finset.sum_range]
    by_cases hs : s = 1
    · subst hs
      rw [ite_eq_left rfl]
      exact Finset.sum_congr rfl fun p _ ↦ ite_eq_left rfl
    · rw [ite_eq_right hs]
      exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun h ↦ hs (Eq.symm h)

/-- Without its box the noise vanishes near the origin. -/
private theorem shotField_removeBox_eq_zero (η : ShotConfig d) {y : Vec d} (hy : ‖y‖ < 9 / 10) :
    (shotField (removeBox η)).1 y = 0 := by
  funext s a b
  rw [shotField_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun c ↦ ?_
  by_cases hc : c ∈ boxCells d
  · rw [removeBox, removeCells_fst_of_mem (Finset.mem_coe.2 hc), Finset.range_zero, Finset.sum_empty]
  · refine Finset.sum_eq_zero fun i _ ↦ shotEntry_eq_zero (not_lt.1 fun h ↦ hc ?_)
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun i ↦ ?_⟩
    have := Finset.mem_Ico.1
      (cell_mem_Ico_of_near (fun i ↦ (norm_le_pi_norm y i).trans_lt hy) h i)
    exact Finset.mem_Ico.2 ⟨by omega, by omega⟩

private theorem clipEntry_swap (amp : ℝ) {η : ShotConfig d} (h1 : (η (swapCell d)).1 = d)
    (h0 : ∀ c ∈ boxCells d, c ≠ swapCell d → (η c).1 = 0)
    (hx : ∀ p, ‖(swapPoints η p).1‖ ≤ 1 / 4)
    (hE : ∑ p, matrixFrobeniusNorm (skewPart (swapPoints η p).2) ≤ 1) (a b : Fin d) (y : Vec d) :
    clipEntry amp (shotField η) a b y = clipEntry amp (shotField (removeBox η)) a b y +
      amp * pointField (skewMarks (swapPoints η)) y a b := by
  rcases lt_or_ge ‖y‖ (9 / 10) with hy | hy
  · have hrem := shotField_removeBox_eq_zero η hy
    have hfield (s : Fin 2) : (shotField η).1 y s =
        if s = 1 then pointField (swapPoints η) y else 0 := by
      funext a b
      rw [shotField_swap h1 h0, hrem, Pi.zero_apply, Matrix.zero_apply, zero_add]
      split_ifs <;> rfl
    have hskew : skewPart ((shotField η).1 y 1) = pointField (skewMarks (swapPoints η)) y := by
      rw [hfield, ite_eq_left rfl, skewPart_pointField]
    rw [clipEntry, clipEntry, hrem, clipPair_zero, clipPair_heavy amp (hfield 0) (hskew ▸
      (matrixFrobeniusNorm_pointField_le _ y).trans hE), hskew, Matrix.zero_apply, zero_add]
    rfl
  · have hfar (p : Fin d) : 1 / 10 ≤ ‖y - (swapPoints η p).1‖ := by
      linarith only [norm_sub_norm_le y (swapPoints η p).1, hx p, hy]
    have hz : pointField (skewMarks (swapPoints η)) y = 0 := pointField_eq_zero hfar
    have hfield : (shotField η).1 y = (shotField (removeBox η)).1 y := by
      funext s a b
      rw [shotField_swap h1 h0, pointField_eq_zero hfar, Matrix.zero_apply, ite_self, add_zero]
    rw [clipEntry, clipEntry, hfield, hz, Matrix.zero_apply, mul_zero, add_zero]

/-- **The swap of one shell.** If the box holds `d` heavy points in the cell at the origin and nothing
else, the points are near the origin and the sizes of the marks sum to at most one, then the shell is
the one without the box plus `A amp Δφ * ∑_p β(· - x_p) E_p`, where `E_p` is the skew part of the
mark. -/
theorem bumpShell_swap (A amp : ℝ) {η : ShotConfig d} (h1 : (η (swapCell d)).1 = d)
    (h0 : ∀ c ∈ boxCells d, c ≠ swapCell d → (η c).1 = 0)
    (hx : ∀ p, ‖(swapPoints η p).1‖ ≤ 1 / 4)
    (hE : ∑ p, matrixFrobeniusNorm (skewPart (swapPoints η p).2) ≤ 1) (x : Vec d) (a b : Fin d) :
    bumpShell A amp η x a b = bumpShell A amp (removeBox η) x a b +
      A * amp * mollify lapKernel (fun y ↦ pointField (skewMarks (swapPoints η)) y a b) x := by
  have hi {g : Vec d → ℝ} (hg : Continuous g) := integrable_mollify contDiff_lapKernel.continuous
    hasCompactSupport_lapKernel hg x
  rw [bumpShell, bumpShell, clipShell_apply, clipShell_apply, mul_assoc, ← mul_add]
  congr 1
  simp only [mollify, clipEntry_swap amp h1 h0 hx hE a b]
  rw [← integral_const_mul, ← integral_add (hi (continuous_clipEntry amp _ a b))
    ((hi (continuous_pointField _ a b)).const_mul amp)]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)

end QuenchedIntermittency.ShellGrowth
