module

public import LagrangianIntermittency.Floor.Face.Cell
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
import LagrangianIntermittency.Floor.Face.Formula
import LagrangianIntermittency.Frozen.existsUnique_isContinuousRep_cube
import LagrangianIntermittency.Frozen.continuousSolution_eq
import LagrangianIntermittency.Peclet.Upper.Rescale
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Dimension.Cells
import AnomalousScaling.Prelim.CountGeo.Paths

/-! # The face average of the increment is the cell gradient (`sections/05-peclet.tex:104-110`)

For `u = continuousSolution M m ξ ω`, `Q = y + □_n` a cell of `𝒞_n(□_{m-2})` and `i` a direction, the
average over `□_0` of the increment `3^{-n}(u(x̂ + 3^n eᵢ) - u(x̂))`, `x̂ = y + 3^n t'`, is `(∂ᵢu)_Q`
(the face formula `liface_face_formula`), and Jensen's inequality gives `|(∂ᵢu)_Q|^p ≤ ∫ |increment|^p`. -/

public section

open MeasureTheory Set Metric Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

private theorem lifaces_weak_congr {V : Set (Vec d)} {i : Fin d} {u u' g : Vec d → ℝ}
    (hw : HasWeakPartialDerivOn V i u g) (h : u' =ᵐ[volume.restrict V] u) :
    HasWeakPartialDerivOn V i u' g := fun φ hφ hc hs ↦ by
  rw [← hw φ hφ hc hs]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]


/-- The continuous representative `u_m[ξ]` is continuous. -/
theorem lifaces_continuous [NeZero d] (M : ABKModel d) (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) :
    Continuous (continuousSolution M m ξ ω) := by
  obtain ⟨u₀, hu₀⟩ := (existsUnique_isContinuousRep_cube M m 0 m ξ ω).exists
  rw [continuousSolution_eq M hu₀]
  exact hu₀.1

/-- The increment across the cell is a continuous function of the point `t` of `□_0`. -/
theorem lifaces_incr_continuous [NeZero d] (M : ABKModel d) (m n : ℤ) (z : Fin d → ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) (i : Fin d) :
    Continuous fun t : Vec d ↦ (3 : ℝ) ^ (-n) * (continuousSolution M m ξ ω
      (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2) + (3 : ℝ) ^ n • Pi.single i 1) -
        continuousSolution M m ξ ω (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2))) := by
  have hcs := lifaces_continuous M m ξ ω
  have hu : Continuous fun t : Vec d ↦ latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2) :=
    continuous_const.add ((continuous_const_smul ((3 : ℝ) ^ n)).comp
      (show Continuous fun t : Vec d ↦ Function.update t i (-1 / 2) from
        continuous_id.update i continuous_const))
  exact continuous_const.mul ((hcs.comp (hu.add continuous_const)).sub (hcs.comp hu))

/-- `3^n ∫_Q ∂ᵢu = ∫_Q faceDiff` for `u = u_m[ξ]` (continuous representative), as an identity for the
average over `□_0` of the rescaled increment. -/
theorem lifaces_cell_average [NeZero d] (M : ABKModel d) {m n : ℤ} (hnm : n + 2 ≤ m) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d) (ξ : Vec d) (i : Fin d) :
    ∫ t in cube (0 : Vec d) 0, (3 : ℝ) ^ (-n) * (continuousSolution M m ξ ω
        (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2) + (3 : ℝ) ^ n • Pi.single i 1) -
      continuousSolution M m ξ ω (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2))) =
      matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ i := by
  obtain ⟨u₀, hu₀⟩ := (existsUnique_isContinuousRep_cube M m 0 m ξ ω).exists
  have hcs : continuousSolution M m ξ ω = u₀ := continuousSolution_eq M hu₀
  obtain ⟨hcont, -, hae⟩ := hu₀
  rw [hcs]
  obtain ⟨w, hw1, hw2⟩ := liface_exists_h1 M.nu_pos m ξ ω
  have hV : IsOpen (cube (0 : Vec d) m) := (cube_isDomain 0 m).1
  have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain 0 m).2.1.measure_lt_top.ne
  have hu0w : u₀ =ᵐ[volume.restrict (cube (0 : Vec d) m)] w.toFun := hae.trans hw1.symm
  have hweak := lifaces_weak_congr (w.hasWeakGradient i) hu0w
  set P := latticePt n z with hP
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hr : (0 : ℝ) < (3 : ℝ) ^ n / 2 := by positivity
  have hQm : closedBall P ((3 : ℝ) ^ n / 2) ⊆ cube (0 : Vec d) m :=
    (liface_closedBall_subset hnm hz).trans (compare_cube_mono 0 (by omega))
  have hg : IntegrableOn (fun x ↦ w.grad x i) (cube (0 : Vec d) m) :=
    (w.gradMemL2 i).integrable one_le_two
  have hu : IntegrableOn u₀ (cube (0 : Vec d) m) :=
    (w.memL2.integrable one_le_two).congr hu0w.symm
  have hface := liface_face_formula hV hweak hg hu hcont.continuousOn hr hQm
  -- the cell average of the gradient
  have hQ : cube P n = ball P ((3 : ℝ) ^ n / 2) := Dimension.cube_eq_ball P n
  have hQV : cube P n ⊆ cube (0 : Vec d) m := by
    rw [hQ]; exact ball_subset_closedBall.trans hQm
  have hae : (fun x ↦ solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x i) =ᵐ[
      volume.restrict (cube P n)] fun x ↦ w.grad x i := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQV hw2] with x hx
    rw [← hx]
  rw [Peclet.lipec_cubeMatrix_mulVec M.nu_pos hnm z hz ω ξ]
  show _ = volumeAverage (cube P n) (fun x ↦ solutionGrad (cube 0 m) (cube_isDomain 0 m)
    (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x i)
  rw [volumeAverage, integral_congr_ae hae, TwoLevel.chain_volume_cube, hQ]
  -- change of variables `x = 3^n t + P`
  have hcv := Book.Ch01.setIntegral_translateSet_smul_set_eq_comp_affine_of_pos h3 P
    (cube (0 : Vec d) 0) (lifaceFaceDiff u₀ P ((3 : ℝ) ^ n / 2) i)
  rw [← lipeu_cube_eq P 0 n, zero_add, hQ] at hcv
  have hpt : ∀ t : Vec d, lifaceFaceDiff u₀ P ((3 : ℝ) ^ n / 2) i ((3 : ℝ) ^ n • t + P) =
      u₀ (P + (3 : ℝ) ^ n • Function.update t i (-1 / 2) + (3 : ℝ) ^ n • Pi.single i 1) -
        u₀ (P + (3 : ℝ) ^ n • Function.update t i (-1 / 2)) := fun t ↦ by
    unfold lifaceFaceDiff
    congr 2 <;> ext j <;> by_cases hj : j = i <;> simp [Function.update, hj] <;> ring
  simp_rw [← hpt, integral_const_mul]
  rw [smul_eq_mul] at hcv
  rw [mul_div_cancel₀ _ two_ne_zero] at hface
  have hF : ∫ a in cube (0 : Vec d) 0, lifaceFaceDiff u₀ P ((3 : ℝ) ^ n / 2) i
      ((3 : ℝ) ^ n • a + P) = (((3 : ℝ) ^ n) ^ d)⁻¹ * ((3 : ℝ) ^ n * ∫ a in ball P ((3 : ℝ) ^ n / 2),
        w.grad a i) := by
    rw [hface, hcv]
    field_simp
  rw [hF, zpow_neg]
  field_simp


/-- **Jensen on the face** (`sections/05-peclet.tex:104-110`, the lower bound): the `p`-th power of the
cell gradient `(𝔹_Q ξ)ᵢ` is at most the average over `□_0` of the `p`-th power of the increment. -/
theorem lifaces_cell_lower [NeZero d] (M : ABKModel d) {m n : ℤ} (hnm : n + 2 ≤ m) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d) (ξ : Vec d) (i : Fin d) {p : ℝ}
    (hp : 1 ≤ p) :
    |matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ i| ^ p ≤
      ∫ t in cube (0 : Vec d) 0, |(3 : ℝ) ^ (-n) * (continuousSolution M m ξ ω
        (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2) + (3 : ℝ) ^ n • Pi.single i 1) -
      continuousSolution M m ξ ω (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2)))| ^ p := by
  rw [← lifaces_cell_average M hnm hz ω ξ i]
  set h : Vec d → ℝ := fun t ↦ (3 : ℝ) ^ (-n) * (continuousSolution M m ξ ω
    (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2) + (3 : ℝ) ^ n • Pi.single i 1) -
      continuousSolution M m ξ ω (latticePt n z + (3 : ℝ) ^ n • Function.update t i (-1 / 2))) with hh
  have hcs := lifaces_continuous M m ξ ω
  have hc : Continuous h := lifaces_incr_continuous M m n z ξ ω i
  have hU : IsCompact (closure (cube (0 : Vec d) 0)) :=
    (cube_isDomain (0 : Vec d) 0).2.1.isCompact_closure
  have hI : ∀ g : Vec d → ℝ, Continuous g → IntegrableOn g (cube (0 : Vec d) 0) := fun g hg ↦
    (hg.continuousOn.integrableOn_compact hU).mono_set subset_closure
  have hvol : (volume (cube (0 : Vec d) 0)).toReal = 1 := by
    rw [TwoLevel.chain_volume_cube]; simp
  have h1 : volume (cube (0 : Vec d) 0) ≠ ⊤ := (cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top.ne
  have h0 : volume (cube (0 : Vec d) 0) ≠ 0 :=
    ((cube_isDomain (0 : Vec d) 0).1.measure_pos volume (cube_isDomain (0 : Vec d) 0).2.2).ne'
  have hJ := (convexOn_rpow hp).map_set_average_le (continuousOn_id.rpow_const fun _ _ ↦ Or.inr
    (by linarith)) isClosed_Ici h0 h1 (Filter.Eventually.of_forall fun x ↦ Set.mem_Ici.2 (abs_nonneg (h x)))
    (hI _ hc.abs) (hI _ (hc.abs.rpow_const fun _ ↦ Or.inr (by linarith)))
  simp only [setAverage_eq, smul_eq_mul, measureReal_def, hvol, inv_one, one_mul] at hJ
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_integral_le_integral_abs) (by linarith)).trans hJ

/-- The points `P + 3^n t'` of the face and of the opposite face lie in `closedBall P (3^n / 2)`. -/
theorem lifaces_norm_le {n : ℤ} {t : Vec d} (ht : t ∈ cube (0 : Vec d) 0) (i : Fin d) {s : ℝ}
    (hs : |s| = 1 / 2) : ‖(3 : ℝ) ^ n • Function.update t i s‖ ≤ (3 : ℝ) ^ n / 2 := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
  have ht' : ∀ k, |t k| < 1 / 2 := fun k ↦ by
    have := mem_cube_iff_norm_sub_lt.1 ht
    rw [sub_zero, zpow_zero] at this
    exact (by simpa using norm_le_pi_norm t k : |t k| ≤ ‖t‖).trans_lt this
  have hw : ‖Function.update t i s‖ ≤ 1 / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k ↦ ?_
    by_cases hk : k = i
    · subst hk; simp [hs]
    · simpa [Function.update_of_ne hk] using (ht' k).le
  rw [norm_smul, Real.norm_of_nonneg h3.le]
  linarith [mul_le_mul_of_nonneg_left hw h3.le]

/-- A pointwise bound on a continuous increment on `□_0` bounds its `p`-th moment. -/
theorem lifaces_setIntegral_le {f : Vec d → ℝ} (hf : Continuous f) {K p : ℝ} (hp : 0 ≤ p)
    (h : ∀ t ∈ cube (0 : Vec d) 0, |f t| ≤ K) :
    ∫ t in cube (0 : Vec d) 0, |f t| ^ p ≤ K ^ p := by
  have hdom := cube_isDomain (0 : Vec d) 0
  have hvol : (volume (cube (0 : Vec d) 0)).toReal = 1 := by
    rw [TwoLevel.chain_volume_cube]; simp
  have hc := hf.abs.rpow_const fun _ ↦ Or.inr hp
  have hU : IsCompact (closure (cube (0 : Vec d) 0)) := hdom.2.1.isCompact_closure
  calc _ ≤ ∫ t in cube (0 : Vec d) 0, K ^ p :=
        setIntegral_mono_on ((hc.continuousOn.integrableOn_compact hU).mono_set subset_closure)
          (integrableOn_const (hdom.2.1.measure_lt_top.ne)) hdom.1.measurableSet fun t ht ↦
          Real.rpow_le_rpow (abs_nonneg _) (h t ht) hp
    _ = _ := by rw [setIntegral_const, measureReal_def, hvol, smul_eq_mul, one_mul]

end LagrangianIntermittency
