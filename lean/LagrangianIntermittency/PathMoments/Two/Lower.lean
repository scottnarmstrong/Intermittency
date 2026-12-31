module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.dissipation
public import LagrangianIntermittency.Frozen.Defs.quenchedLagDissipationFn
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.Defs.Box
import LagrangianIntermittency.PathMoments.Occupation.Energy
import SpontaneousStochasticity.Viscous.Killed.Cube

/-!
# The pathwise lower bound of order two (`sections/08-two.tex:39–44`)

If the reversed particle started in `□_{m−3}` leaves `□_{m−2}` before the time `t ≤ τ_n` with
probability at most `½`, and `D_{□_{m−3}} ≥ σ̄_m/2`, then
`D^L_2(m,n;ξ,ω) ≥ 3^{−d} t σ̄_m/2`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- The lower bound of 08:40–42 for one sample. -/
theorem ljtwoA_quenched_ge (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (m n : ℤ) (ξ : Vec d) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) {t : ℝ}
    (ht0 : 0 < t) (ht : t ≤ diffusiveTime M n)
    (hexit : ∀ x ∈ cube (0 : Vec d) (m - 3),
      (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω) x).toMeasure
        {p | ContinuousPath.exitTime (cube (0 : Vec d) (m - 2)) p ≤ ENNReal.ofReal t} ≤ 2⁻¹)
    (hD : sigmaBar M m / 2 ≤ dissipation M m (cube 0 (m - 3)) ξ ω) :
    ENNReal.ofReal ((3 ^ d : ℝ)⁻¹ * t * sigmaBar M m / 2) ≤
      quenchedLagDissipationFn M hd hγ 2 m n ξ ω := by
  have := neZero_of_model M
  have hτ : 0 < diffusiveTime M n := ht0.trans_le ht
  set L := cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω) with hL
  have hweight : ∀ x ∈ cube (0 : Vec d) (m - 3),
      ENNReal.ofReal (t / (2 * diffusiveTime M n)) ≤
        ljtwo_weight L (cube 0 m) (cube 0 (m - 2)) (diffusiveTime M n).toNNReal x := by
    intro x hx
    have hW : IsOpen (cube (0 : Vec d) (m - 2)) := (cube_isDomain _ _).1
    refine le_trans ?_ (ljtwo_exit_le_weight L hW (compare_cube_mono 0 (by omega))
      subset_rfl (Real.toNNReal_le_toNNReal ht) x)
    have : IsProbabilityMeasure (L x).toMeasure := (L x).2
    have hP : (2 : ℝ≥0∞)⁻¹ ≤ (L x).toMeasure
        {p | ContinuousPath.exitTime (cube (0 : Vec d) (m - 2)) p ≤ ENNReal.ofReal t}ᶜ := by
      rw [prob_compl_eq_one_sub (s := {p | ContinuousPath.exitTime (cube (0 : Vec d) (m - 2)) p ≤
        ENNReal.ofReal t})
        (measurableSet_le (ContinuousPath.measurable_exitTime _ hW) measurable_const),
        ← ENNReal.one_sub_inv_two]
      exact tsub_le_tsub_left (hexit x hx) 1
    simp only [compl_ofPred, not_le] at hP
    refine le_trans (le_of_eq ?_) (mul_le_mul_right hP _)
    change _ = ENNReal.ofReal t / ENNReal.ofReal (diffusiveTime M n) * 2⁻¹
    rw [← ENNReal.ofReal_div_of_pos hτ, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_mul (div_nonneg ht0.le hτ.le)]
    congr 1
    ring
  have hvol (k : ℤ) : volume (cube (0 : Vec d) k) = ENNReal.ofReal (((3 : ℝ) ^ k) ^ d) := by
    rw [← AnomalousScaling.TwoLevel.chain_volume_cube (0 : Vec d) k,
      ENNReal.ofReal_toReal (volume_cube_lt_top 0 k).ne]
  have hsub : cube (0 : Vec d) (m - 3) ⊆ cube 0 m := compare_cube_mono 0 (by omega)
  have hint : ENNReal.ofReal (t / (2 * diffusiveTime M n)) *
      (ENNReal.ofReal (2 * dissipation M m (cube 0 (m - 3)) ξ ω) *
        volume (cube (0 : Vec d) (m - 3))) ≤
      ∫⁻ x in cube 0 m, ljtwo_density M m ξ ω x *
        ljtwo_weight L (cube 0 m) (cube 0 (m - 2)) (diffusiveTime M n).toNNReal x := by
    rw [← ljtwo_lintegral_density M m ξ ω hsub,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set hsub)
    refine setLIntegral_mono' (AnomalousScaling.measurableSet_cube _ _) fun x hx ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_right (hweight x hx) _
  rw [ljtwo_quenched_eq_occupation M hd hγ m n ξ hω]
  refine le_trans ?_ (mul_le_mul_right hint _)
  have h3 (k : ℤ) : (0 : ℝ) < ((3 : ℝ) ^ k) ^ d := pow_pos (zpow_pos three_pos _) _
  have h32 : ((3 : ℝ) ^ (m - 2)) ^ d = 3 ^ d * ((3 : ℝ) ^ (m - 3)) ^ d := by
    rw [← mul_pow, show m - 2 = 1 + (m - 3) by ring, zpow_add₀ three_ne_zero, zpow_one]
  have hD0 : 0 ≤ 2 * dissipation M m (cube 0 (m - 3)) ξ ω :=
    mul_nonneg zero_le_two ((div_nonneg (Annealed.sigmaBar M m).2.le zero_le_two).trans hD)
  rw [hvol, hvol, ← ENNReal.ofReal_div_of_pos (h3 _), ← ENNReal.ofReal_mul hD0,
    ← ENNReal.ofReal_mul (div_nonneg ht0.le (mul_nonneg zero_le_two hτ.le)),
    ← ENNReal.ofReal_mul (div_nonneg hτ.le (h3 _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hv := (h3 (m - 3)).ne'
  have h3d : (3 : ℝ) ^ d ≠ 0 := pow_ne_zero _ three_ne_zero
  calc (3 ^ d : ℝ)⁻¹ * t * sigmaBar M m / 2 = (3 ^ d : ℝ)⁻¹ * t * (sigmaBar M m / 2) := by ring
    _ ≤ (3 ^ d : ℝ)⁻¹ * t * dissipation M m (cube 0 (m - 3)) ξ ω := by gcongr
    _ = _ := by
      rw [h32]
      field_simp

end LagrangianIntermittency.PathMoments
