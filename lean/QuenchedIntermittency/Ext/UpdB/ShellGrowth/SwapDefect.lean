module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.RemoveSample
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.SwapPoints
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_addShells
public import QuenchedIntermittency.Frozen.Defs.Separation_qicm_shellShift
import AnomalousScaling.Block.Block.Matrix
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import QuenchedIntermittency.Ext.Upd.Annulus.BoundedScaling
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldLaplacian
import QuenchedIntermittency.Separation.CameronMartin.Shift

/-! # The new sample is a small perturbation of the removed sample plus the shift

Section 12 of Theorem `t.bs.laplace`(b) (`sections/13-bshells.tex:124-163`), in the form with removed noise.
If in every box at a scale `k ∈ I` there are `d` heavy points close to the prescribed marked points
`(z_p, E_p)` and nothing else, then the sample is

`removedSample + g + shellShift γ f (A amp) I`,

where `f = Δ ∑_p φ̃(· - z_p) E_p` is the same for all scales, and `g_k` vanishes off `□_k` and has
weighted `C²` size at most one (`noiseSample_swap`). -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel
open QuenchedIntermittency.Separation
open scoped ContDiff

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-! ## Marked points close to the prescribed ones -/

/-- The marked points `q` close to `(z, E)`, up to the symmetric part of the mark:
`10 |q.1 - z| < ε`, and the entries of the skew part of `q.2` differ from those of `E` by less than
`ε`. Also `|q.1|_∞ < 1/4`, and the size of the skew part exceeds that of `E` by less than
`1/(2d)`. -/
@[expose] def swapNear (ε : ℝ) (z : Vec d) (E : Mat d) : Set (Vec d × Mat d) :=
  {q | ‖q.1‖ < 1 / 4 ∧ matrixFrobeniusNorm (skewPart q.2) < matrixFrobeniusNorm E + 1 / (2 * d) ∧
    10 * vecNorm (q.1 - z) < ε ∧ ∀ a b, |skewPart q.2 a b - E a b| < ε}

private theorem abs_spreadKernel_sub_le (y u z : Vec d) :
    |spreadKernel (y - u) - spreadKernel (y - z)| ≤ 10 * vecNorm (u - z) := by
  have h1 := chain_vecNorm_add_le (y - u) (u - z)
  have h2 := chain_vecNorm_add_le (y - z) (z - u)
  rw [sub_add_sub_cancel] at h1 h2
  rw [vecNorm_sub_rev z u] at h2
  rw [spreadKernel, spreadKernel, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans (abs_le.2 ⟨?_, ?_⟩)
  · linarith only [h1, h2]
  · linarith only [h1, h2]

/-- The fields of two families of close marked points differ by at most `2dε`. -/
private theorem abs_pointField_sub_le {ε : ℝ} {z : Fin d → Vec d} {E : Fin d → Mat d}
    {q : Fin d → Vec d × Mat d} (hq : ∀ p, q p ∈ swapNear ε (z p) (E p))
    (hsize : ∀ p, matrixFrobeniusNorm (skewPart (q p).2) ≤ 1) (y : Vec d) (a b : Fin d) :
    |pointField (skewMarks q) y a b - pointField (fun p ↦ (z p, E p)) y a b| ≤ d * (2 * ε) := by
  rw [pointField, pointField, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (2 * ε) fun p _ ↦ ?_).trans_eq (by simp))
  obtain ⟨-, -, h1, h2⟩ := hq p
  have h3 := abs_spreadKernel_sub_le y (q p).1 (z p)
  have h4 := (abs_entry_le_matrixFrobeniusNorm (skewPart (q p).2) a b).trans (hsize p)
  have h5 : |spreadKernel (y - z p)| ≤ 1 := by
    rw [abs_of_nonneg (spreadKernel_nonneg _)]
    exact spreadKernel_le_one _
  have h6 : spreadKernel (y - (q p).1) * skewPart (q p).2 a b - spreadKernel (y - z p) * E p a b =
      (spreadKernel (y - (q p).1) - spreadKernel (y - z p)) * skewPart (q p).2 a b +
        spreadKernel (y - z p) * (skewPart (q p).2 a b - E p a b) := by ring
  change |spreadKernel (y - (q p).1) * skewPart (q p).2 a b - spreadKernel (y - z p) * E p a b| ≤ _
  rw [h6]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h7 := mul_le_of_le_one_right (abs_nonneg
    (spreadKernel (y - (q p).1) - spreadKernel (y - z p))) h4
  have h8 := mul_le_of_le_one_left (abs_nonneg (skewPart (q p).2 a b - E p a b)) h5
  linarith only [h1, (h2 a b).le, h3, h7, h8]

/-- The accuracy `ε` of the new points, for the amplitude `K = A amp`. -/
@[expose] noncomputable def swapTol (d : ℕ) (K : ℝ) : ℝ :=
  1 / (1 + 6 * (1 + d : ℝ) ^ 4 * kernelMass (lapKernel : Vec d → ℝ) * |K| * d)

private theorem swapTol_den_pos (d : ℕ) (K : ℝ) :
    0 < 1 + 6 * (1 + d : ℝ) ^ 4 * kernelMass (lapKernel : Vec d → ℝ) * |K| * d := by
  have := kernelMass_nonneg (lapKernel : Vec d → ℝ)
  positivity

theorem swapTol_pos (d : ℕ) (K : ℝ) : 0 < swapTol d K := one_div_pos.2 (swapTol_den_pos d K)

/-! ## The defect of one shell -/

/-- The difference of the new shell and the shell without the box plus `K f`. -/
@[expose] noncomputable def swapDefect (A amp : ℝ) (f : ShellField d) (η : ShotConfig d) :
    ShellField d :=
  ShellField.add (bumpShell A amp η)
    (ShellField.scale (-1) (ShellField.add (bumpShell A amp (removeBox η))
      (ShellField.scale (A * amp) f)))

/-- The configurations with `d` heavy points in the cell at the origin, the `p`-th in `O p`, and with
no other points in the box `[-2,2)^d`. -/
@[expose] def swapSet (O : Fin d → Set (Vec d × Mat d)) : Set (ShotConfig d) :=
  {η | (η (swapCell d)).1 = d ∧ (∀ c ∈ boxCells d, c ≠ swapCell d → (η c).1 = 0) ∧
    ∀ p, swapPoints η p ∈ O p}

section Defect

variable {A amp ε : ℝ} {z : Fin d → Vec d} {E : Fin d → Mat d} {f : ShellField d} {η : ShotConfig d}

private theorem sum_size_le (hEsum : ∑ p, matrixFrobeniusNorm (E p) ≤ 1 / 2)
    (hη : η ∈ swapSet fun p ↦ swapNear ε (z p) (E p)) :
    ∑ p, matrixFrobeniusNorm (skewPart (swapPoints η p).2) ≤ 1 := by
  refine (Finset.sum_le_sum fun p _ ↦ (hη.2.2 p).2.1.le).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : (d : ℝ) * (1 / (2 * d)) ≤ 1 / 2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · norm_num
    · have : (0 : ℝ) < d := by exact_mod_cast hd
      exact le_of_eq (by field_simp)
  linarith only [hEsum, h]

/-- The defect is the convolution of `Δφ` with the difference of the two fields. -/
private theorem swapDefect_apply (hE : ∀ p a b, E p a b = -E p b a)
    (hEsum : ∑ p, matrixFrobeniusNorm (E p) ≤ 1 / 2)
    (hf : ∀ x, f x = entryLaplacian (bumpPotential smoothProfile z E) x)
    (hη : η ∈ swapSet fun p ↦ swapNear ε (z p) (E p)) (x : Vec d) (a b : Fin d) :
    swapDefect A amp f η x a b = mollify lapKernel (fun y ↦ A * amp *
      (pointField (skewMarks (swapPoints η)) y a b - pointField (fun p ↦ (z p, E p)) y a b)) x := by
  have hi {g : Vec d → ℝ} (hg : Continuous g) := integrable_mollify contDiff_lapKernel.continuous
    hasCompactSupport_lapKernel hg x
  have h1 := bumpShell_swap A amp hη.1 hη.2.1 (fun p ↦ (hη.2.2 p).1.le) (sum_size_le hEsum hη) x a b
  have h2 := entryLaplacian_bumpPotential_smoothProfile (z := z) hE
    (hEsum.trans (by norm_num)) x a b
  have h3 : swapDefect A amp f η x a b = bumpShell A amp η x a b +
      -1 * (bumpShell A amp (removeBox η) x a b + A * amp * f x a b) := rfl
  rw [h3, h1, hf, h2]
  have h4 : mollify lapKernel (fun y ↦ A * amp * (pointField (skewMarks (swapPoints η)) y a b -
      pointField (fun p ↦ (z p, E p)) y a b)) x =
      A * amp * (mollify lapKernel (fun y ↦ pointField (skewMarks (swapPoints η)) y a b) x -
        mollify lapKernel (fun y ↦ pointField (fun p ↦ (z p, E p)) y a b) x) := by
    simp only [mollify]
    rw [← integral_sub (hi (continuous_pointField _ a b)) (hi (continuous_pointField _ a b)),
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)
  rw [h4]
  ring

/-- The defect vanishes off the unit cube. -/
private theorem swapDefect_eq_zero (hz : ∀ p, ‖z p‖ ≤ 1 / 5) (hE : ∀ p a b, E p a b = -E p b a)
    (hEsum : ∑ p, matrixFrobeniusNorm (E p) ≤ 1 / 2)
    (hf : ∀ x, f x = entryLaplacian (bumpPotential smoothProfile z E) x)
    (hη : η ∈ swapSet fun p ↦ swapNear ε (z p) (E p)) {x : Vec d} (hx : 1 / 2 ≤ ‖x‖) :
    swapDefect A amp f η x = 0 := by
  funext a b
  rw [swapDefect_apply hE hEsum hf hη]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : vecNorm t ≤ 1 / 10
  · have h1 := (ShellField.norm_vec_le_vecNorm t).trans ht
    have h2 := norm_sub_norm_le x t
    have h3 : pointField (skewMarks (swapPoints η)) (x - t) = 0 := pointField_eq_zero fun p ↦ by
      have h4 : ‖(skewMarks (swapPoints η) p).1‖ < 1 / 4 := (hη.2.2 p).1
      linarith only [h1, h2, h4, hx, norm_sub_norm_le (x - t) (skewMarks (swapPoints η) p).1]
    have h5 : pointField (fun p ↦ (z p, E p)) (x - t) = 0 := pointField_eq_zero fun p ↦ by
      linarith only [h1, h2, hz p, hx, norm_sub_norm_le (x - t) (z p)]
    simp only [h3, h5, sub_self, Matrix.zero_apply, mul_zero, Pi.zero_apply]
  · simp only [lapKernel_eq_zero ht, zero_mul, Pi.zero_apply]

/-- The defect has `C²` size at most one if the points are close enough to the prescribed ones. -/
private theorem shellWeight_swapDefect_le (hE : ∀ p a b, E p a b = -E p b a)
    (hEsum : ∑ p, matrixFrobeniusNorm (E p) ≤ 1 / 2)
    (hf : ∀ x, f x = entryLaplacian (bumpPotential smoothProfile z E) x)
    (hη : η ∈ swapSet fun p ↦ swapNear (swapTol d (A * amp)) (z p) (E p)) (x : Vec d) :
    shellWeight 0 (swapDefect A amp f η) x ≤ 1 := by
  set ε := swapTol d (A * amp)
  have hε : 0 < ε := swapTol_pos d _
  have hK0 : 0 ≤ |A * amp| * (d * (2 * ε)) := by positivity
  have hm := kernelMass_nonneg (lapKernel : Vec d → ℝ)
  have hsize (p : Fin d) : matrixFrobeniusNorm (skewPart (swapPoints η p).2) ≤ 1 :=
    (Finset.single_le_sum (f := fun p ↦ matrixFrobeniusNorm (skewPart (swapPoints η p).2))
      (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ p)).trans (sum_size_le hEsum hη)
  obtain ⟨h1, h2, h3⟩ := shell_norms_le (j := swapDefect A amp f η) (x := x)
    (mul_nonneg hm hK0) fun l hl a b ↦ by
      rw [show (fun y ↦ swapDefect A amp f η y a b) = _ from
        funext fun y ↦ swapDefect_apply hE hEsum hf hη y a b]
      refine abs_coordDerivs_mollify_le contDiff_lapKernel hasCompactSupport_lapKernel
        (continuous_const.mul ((continuous_pointField _ a b).sub (continuous_pointField _ a b))) hK0
        (fun t _ ↦ ?_) l (hl.trans (by norm_num))
      refine (abs_mul (A * amp) _).trans_le ?_
      exact mul_le_mul_of_nonneg_left (abs_pointField_sub_le hη.2.2 hsize _ a b) (abs_nonneg _)
  have h4 : 3 * ((1 + d : ℝ) ^ 4 * (kernelMass (lapKernel : Vec d → ℝ) *
      (|A * amp| * (d * (2 * ε))))) ≤ 1 := by
    have h5 : 3 * ((1 + d : ℝ) ^ 4 * (kernelMass (lapKernel : Vec d → ℝ) *
        (|A * amp| * (d * (2 * ε))))) =
        6 * (1 + d : ℝ) ^ 4 * kernelMass (lapKernel : Vec d → ℝ) * |A * amp| * d /
          (1 + 6 * (1 + d : ℝ) ^ 4 * kernelMass (lapKernel : Vec d → ℝ) * |A * amp| * d) := by
      simp only [ε, swapTol]
      ring
    rw [h5, div_le_one (swapTol_den_pos d _)]
    linarith only
  rw [shellWeight, zpow_zero, mul_zero, zpow_zero, one_mul, one_mul]
  linarith only [h1, h2, h3, h4]

end Defect

/-! ## The whole sample -/

/-- The normalized size of a rescaled shell is the size of the shell at the rescaled point. -/
theorem countShellSize_triadicScale (γ : ℝ) (k : ℤ) (j : ShellField d) (x : Vec d) :
    countShellSize γ k (ShellField.triadicScale γ k j) x = shellWeight 0 j (((3 : ℝ) ^ k)⁻¹ • x) := by
  change (3 : ℝ) ^ (-(γ * k)) * shellWeight k (ShellField.triadicScale γ k j) x = _
  rw [shellWeight_triadicScale, ← mul_assoc, ← Real.rpow_add three_pos, neg_add_cancel,
    Real.rpow_zero, one_mul]

/-- **The swap.** If at every scale `k ∈ I` the box holds `d` heavy points close to the prescribed
ones and nothing else, then the sample is the removed sample plus the shift of the shells `k ∈ I` by the
one profile `f`, up to a field `g` with `g_k = 0` off `□_k` and with weighted `C²` size at most one. -/
theorem noiseSample_swap (γ A amp : ℝ) {z : Fin d → Vec d} {E : Fin d → Mat d} {f : ShellField d}
    (hz : ∀ p, ‖z p‖ ≤ 1 / 5) (hE : ∀ p a b, E p a b = -E p b a)
    (hEsum : ∑ p, matrixFrobeniusNorm (E p) ≤ 1 / 2)
    (hf : ∀ x, f x = entryLaplacian (bumpPotential smoothProfile z E) x) (I : Finset ℤ)
    {η : ℤ → ShotConfig d}
    (hη : ∀ k ∈ I, η k ∈ swapSet fun p ↦ swapNear (swapTol d (A * amp)) (z p) (E p)) :
    ∃ g : ℤ → ShellField d, (∀ k ∉ I, ∀ x, g k x = 0) ∧
      (∀ k, ∀ x ∉ cube (0 : Vec d) k, g k x = 0) ∧ (∀ k x, countShellSize γ k (g k) x ≤ 1) ∧
      noiseSample γ A amp η = qicm_addShells (qicm_addShells (removedSample γ A amp I η) g)
        (qicm_shellShift γ f (A * amp) I) := by
  classical
  let D (k : ℤ) : ShellField d := if k ∈ I then swapDefect A amp f (η k) else ShellField.zero d
  have hD (k : ℤ) (hk : k ∈ I) : D k = swapDefect A amp f (η k) := ite_eq_left hk
  have hD0 (k : ℤ) (hk : k ∉ I) : D k = ShellField.zero d := ite_eq_right hk
  refine ⟨fun k ↦ ShellField.triadicScale γ k (D k), fun k hk x ↦ ?_, fun k x hx ↦ ?_,
    fun k x ↦ ?_, funext fun k ↦ ShellField.ext fun x ↦ ?_⟩
  · dsimp only
    rw [hD0 k hk, ShellField.triadicScale_apply]
    exact smul_zero _
  · dsimp only
    by_cases hk : k ∈ I
    · have h3 : (0 : ℝ) < 3 ^ k := zpow_pos three_pos k
      rw [mem_cube_iff_norm_sub_lt, sub_zero, not_lt] at hx
      rw [hD k hk, ShellField.triadicScale_apply, swapDefect_eq_zero hz hE hEsum hf (hη k hk),
        smul_zero]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h3.le, inv_mul_eq_div, le_div_iff₀ h3]
      linarith only [hx]
    · rw [hD0 k hk, ShellField.triadicScale_apply]
      exact smul_zero _
  · rw [countShellSize_triadicScale]
    by_cases hk : k ∈ I
    · rw [hD k hk]
      exact shellWeight_swapDefect_le hE hEsum hf (hη k hk) _
    · rw [hD0 k hk]
      have h1 := Algsuperdiff.Section3.Provider.Stream.matrixDerivativeNorm_zero_le (d := d)
      have h2 := Algsuperdiff.Section3.Provider.Stream.matrixSecondDerivativeNorm_zero_le (d := d)
      rw [shellWeight, ShellField.zero_apply, ShellField.zero_deriv, ShellField.zero_secondDeriv,
        matrixOperatorNorm_zero, zpow_zero, mul_zero, zpow_zero]
      linarith only [h1, h2]
  · rw [qicm_addShells_apply, qicm_addShells_apply]
    by_cases hk : k ∈ I
    · rw [hD k hk, qicm_shellShift, ite_eq_left hk]
      simp only [removedSample, noiseSample, removeBoxes, ite_eq_left hk, swapDefect,
        ShellField.triadicScale_apply, ShellField.scale_apply, ShellField.add_apply]
      module
    · rw [hD0 k hk, removedSample_of_notMem γ A amp hk, qicm_shellShift, ite_eq_right hk,
        ShellField.triadicScale_apply]
      change _ = _ + Real.rpow 3 (γ * k) • (0 : Mat d) + 0
      rw [smul_zero, add_zero, add_zero]

end QuenchedIntermittency.ShellGrowth
