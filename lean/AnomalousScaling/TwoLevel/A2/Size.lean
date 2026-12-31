module

public import AnomalousScaling.TwoLevel.A1.ParentFit
public import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.FirstOrder.OneShellA.Affine
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddCompose
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue

/-!
# Size of the two-level remainder on the child cube

The deterministic estimate in Step 2 of Theorem `t.two.level` (a),
`sections/09-two-levels.tex:436–440`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder (affineDistOn_congr_ae affineExcessRaw_congr_ae)

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem childOscillation_le_norm {z : Vec d} {l : ℤ} {F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict (cube z l))) :
    cubeOscillation (cube z l) l F ≤ (3 : ℝ) ^ (-l) * normalizedL2On (cube z l) F := by
  let W := cube z l
  let box := isBox_cube z l
  let : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2
    box.isBounded.measure_lt_top.ne
  have hpos : 0 < volume W := pos_iff_ne_zero.mpr (by
    intro hz
    have := box.volume_toReal_pos
    change 0 < (volume W).toReal at this
    rw [hz, ENNReal.toReal_zero] at this
    exact (lt_irrefl _ this))
  have h := normalizedL2On_sub_average_le_sub_const hpos box.isBounded.measure_lt_top.ne
    (hF.integrable one_le_two) hF.integrable_sq 0
  exact mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using h) (zpow_nonneg three_pos.le _)

private theorem childOscillation_affine {z : Vec d} {l : ℤ} (c : ℝ) (g : Vec d)
    (hF : MemLp (affineEval c g) 2 (volume.restrict (cube z l))) :
    cubeOscillation (cube z l) l (affineEval c g) ≤ vecNorm g := by
  let W := cube z l
  have hdist : affineDistOn W (affineEval c g) c g = 0 := by
    simp [affineDistOn, normalizedL2On, volumeAverage]
  have hex : affineExcessRaw W (affineEval c g) = 0 :=
    le_antisymm ((affineExcessRaw_le_affineDistOn W _ c g).trans_eq hdist)
      (affineExcessRaw_nonneg _ _)
  have h := (two_pyth (isBox_cube z l) hF (hdist.trans hex.symm)).2
  rw [affineExcessScaled, hex, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
    ← vecNorm_sq_eq_vecNormSq] at h
  exact le_of_sq_le_sq (h.trans (by linarith only [sq_nonneg (vecNorm g)])) (vecNorm_nonneg g)

/-- The child remainder has oscillation bounded by the parent's affine excess, its
fit-slope error relative to the fresh matrix, and the scaled norm of the child's
zero-trace correction. -/
theorem twoLevel_child_oscillation_le [NeZero d] (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    let z := latticePt n i.1.1
    let W := cube z L
    let f := fun x ↦ twoU M n m ω ξ x - vecDot ξ x
    let t := matVecMul (blockFresh M hs i ω) ξ
    let fV := fun x ↦ twoV M hs i ω ξ x - vecDot (matVecMul (1 + blockFresh M hs i ω) ξ) x
    let hW : W ⊆ cube (latticePt n (0 : Fin d → ℤ)) m :=
      (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
    let hf := memLp_twoU_sub_affine M n m ω ξ hW
    cubeOscillation W L (twoW M hs i ω ξ) ≤
      affineExcessScaled L W f + vecNorm (affineSlope W (cube_isDomain z L) (hf.toLp f) - t) +
        (3 : ℝ) ^ (-L) * normalizedL2On W fV := by
  intro z W f t fV hW hf
  let hU := cube_isDomain z L
  let g := affineSlope W hU (hf.toLp f)
  let : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2
    hU.2.1.measure_lt_top.ne
  obtain ⟨a, ha⟩ := (eq_affineSlope_iff W hU (hf.toLp f) g).1 rfl
  have hmin : affineDistOn W f a g = affineExcessRaw W f := by
    rw [← affineDistOn_congr_ae hf.coeFn_toLp, ← affineExcessRaw_congr_ae hf.coeFn_toLp]
    exact ha
  have haff (c : ℝ) (b : Vec d) : MemLp (affineEval c b) 2 (volume.restrict W) := by
    have hc : Continuous (affineEval c b) := by unfold affineEval vecDot; fun_prop
    obtain ⟨B, hB⟩ := hU.2.1.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable B
      (ae_restrict_of_ae_restrict_of_subset subset_closure
        (ae_restrict_of_forall_mem isClosed_closure.measurableSet hB))
  let r := fun x ↦ f x - affineEval a g x
  let A := affineEval a (g - t)
  have hr : MemLp r 2 (volume.restrict W) := hf.sub (haff a g)
  have hA := haff a (g - t)
  have hv : MemLp fV 2 (volume.restrict W) := by
    let η := matVecMul (1 + blockFresh M hs i ω) ξ
    let aL := coeffField M.nu L ω
    let hL := coeffField_isUniformlyElliptic M.nu_pos L ω hU.2.1
    change MemLp (fun x ↦ vecDot η x +
      (solutionZeroTrace W hU aL hL η 0).toL2 x - vecDot η x) 2 (volume.restrict W)
    simpa only [add_sub_cancel_left] using (Lp.memLp (solutionZeroTrace W hU aL hL η 0).toL2)
  have hdecomp : twoW M hs i ω ξ = fun x ↦ r x - (fV x - A x) := by
    funext x
    have hη : matVecMul (1 + blockFresh M hs i ω) ξ = ξ + t := by
      change (1 + blockFresh M hs i ω).mulVec ξ = ξ + (blockFresh M hs i ω).mulVec ξ
      rw [Matrix.add_mulVec, Matrix.one_mulVec]
    simp only [twoW, r, f, fV, A, affineEval, hη, sub_eq_add_neg, vecDot_add_left, vecDot_neg_left]
    ring
  have hres : cubeOscillation W L r ≤ affineExcessScaled L W f := by
    refine (childOscillation_le_norm hr).trans_eq ?_
    rw [affineExcessScaled, ← hmin]
    rfl
  rw [hdecomp]
  calc
    _ ≤ cubeOscillation W L r + cubeOscillation W L (fun x ↦ fV x - A x) :=
      FirstOrder.osa_cubeOscillation_sub_le z L hr (hv.sub hA)
    _ ≤ cubeOscillation W L r + (cubeOscillation W L fV + cubeOscillation W L A) :=
      add_le_add le_rfl (FirstOrder.osa_cubeOscillation_sub_le z L hv hA)
    _ ≤ affineExcessScaled L W f + ((3 : ℝ) ^ (-L) * normalizedL2On W fV + vecNorm (g - t)) :=
      add_le_add hres (add_le_add (childOscillation_le_norm hv) (childOscillation_affine _ _ hA))
    _ = _ := by rw [add_comm ((3 : ℝ) ^ (-L) * normalizedL2On W fV), ← add_assoc]

end AnomalousScaling.TwoLevel
