module

public import SpontaneousStochasticity.Smoothrate.Projection
import SpontaneousStochasticity.Smoothrate.ProjectionAgreement
import SpontaneousStochasticity.Cellpair.FractionalProjection

/-! # The fractional Sobolev error of cell averaging -/

public section

namespace SpontaneousStochasticity.Smoothrate

open Algsuperdiff.Section4.Provider.ExcessDecay Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form.ZeroTraceSobolev

private theorem norm_sq_scalarL2 {d : ℕ} {Q : Set (Vec d)} (u : ScalarL2 Q) :
    ‖u‖ ^ 2 = ∫ x in Q, (u x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply, pow_two]

private theorem smoothrate_projection_norm_sq_eq {d : ℕ} (M : ℕ+) (ell : ℕ)
    (w : ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ)))) :
    let V := openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))
    let Q := originCube d (M : ℕ)
    let F := zeroExtend V w
    ‖w - smoothrateProjection d M ell w‖ ^ 2 =
      ∫ x in openCubeSet Q, (F x - cubeProjection Q ell F x) ^ 2 := by
  intro V Q F
  have hQ : openCubeSet Q = V := (Cellpair.triadicCube_eq_cellpair_openCubeSet d M).symm
  have hV : MeasurableSet V := (killed_openCube_domain (0 : Vec d) _).isOpen.measurableSet
  rw [hQ, norm_sq_scalarL2]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub w (smoothrateProjection d M ell w),
    smoothrate_projection_ae_eq_cubeProjection M ell w, ae_restrict_mem (μ := volume) hV]
    with x hsub hp hx
  rw [hsub, Pi.sub_apply, hp]
  exact congrArg (fun t : ℝ => (t - cubeProjection Q ell F x) ^ 2)
    (zeroExtend_of_mem w hx).symm

/-- The normalized indicators give the `δ^(5/8)` projection error with a
constant that depends on the dimension alone. -/
theorem exists_smoothrate_projection_error (d : ℕ) [NeZero d] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (M : ℕ+) (ell : ℕ),
      let V := openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))
      ∀ (w : ScalarL2 V) (C : ℝ), HasSobolevNormLE (5 / 8) (zeroExtend V w) C →
        ‖w - smoothrateProjection d M ell w‖ ≤ B * (operatorCellSide M ell) ^ (5 / 8 : ℝ) * C := by
  obtain ⟨B, hB, hproj⟩ :=
    Cellpair.exists_cellpair_fractional_projection_sq_le d (θ := 5 / 8) (by norm_num) (by norm_num)
  refine ⟨Real.sqrt B, Real.sqrt_nonneg B, ?_⟩
  intro M ell V w C hC
  let Q := originCube d (M : ℕ)
  let F := zeroExtend V w
  have hV : MeasurableSet V := (killed_openCube_domain (0 : Vec d) _).isOpen.measurableSet
  have hF : MemLp F 2 volume :=
    (memLp_indicator_iff_restrict hV).2 (Lp.memLp w)
  have hs : cubeScaleFactor Q / (3 : ℝ) ^ ell = operatorCellSide M ell := by
    rw [cubeScaleFactor_originCube, zpow_natCast,
      div_eq_iff (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0)), mul_comm]
    exact (operatorCellSide_mul M ell).symm
  have hpos := operatorCellSide_pos M ell
  have hCn : 0 ≤ C := by
    obtain ⟨_, v, _, _, hv⟩ := hC
    exact (norm_nonneg v).trans hv
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hpos.le _)) hCn)).1
  rw [smoothrate_projection_norm_sq_eq M ell w, mul_pow, mul_pow, Real.sq_sqrt hB,
    ← Real.rpow_mul_natCast hpos.le, show (5 / 8 : ℝ) * (2 : ℕ) = 2 * (5 / 8 : ℝ) by norm_num]
  simpa only [hs] using hproj Q ell F hF C hC

end SpontaneousStochasticity.Smoothrate
