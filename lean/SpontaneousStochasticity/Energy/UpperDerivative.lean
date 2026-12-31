module

public import SpontaneousStochasticity.Blocks.LipschitzGauge
public import SpontaneousStochasticity.Interfaces.Compare
import Algsuperdiff.Section5.Support.ShellPerturbation
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Gridholder.ABK

/-! # The finite upper increment on the base cube -/

public section

namespace SpontaneousStochasticity.Energy

open MeasureTheory Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section5.Support
open Interfaces.Compare
open scoped Matrix.Norms.Elementwise

private theorem energy_coordinate_fderiv_le {d : ℕ} {B : Vec d → Mat d} {x : Vec d}
    (hB : DifferentiableAt ℝ B x) (i j : Fin d) :
    ‖fderiv ℝ (fun y => B y i j) x‖ ≤ ‖fderiv ℝ B x‖ := by
  let L₁ : (Fin d → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) i
  let L₂ : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j
  let L : Mat d →L[ℝ] ℝ := L₂.comp L₁
  have he : fderiv ℝ (fun y => B y i j) x = L.comp (fderiv ℝ B x) :=
    (L.hasFDerivAt.comp x hB.hasFDerivAt).fderiv
  rw [he]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  change ‖fderiv ℝ B x v i j‖ ≤ _
  exact ((norm_le_pi_norm (fderiv ℝ B x v i) j).trans (norm_le_pi_norm (fderiv ℝ B x v) i)).trans
    ((fderiv ℝ B x).le_opNorm v)

/-- The scaled derivative test on the enlarged cube bounds the derivatives
of each entry on the base cube, for either orientation. -/
theorem block_upper_derivative_readout {d : ℕ} {γ cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ) (ω : ShellSequence d) (adjoint : Bool) {η : ℝ}
    (hsize : Blocks.upperBlockDerivativeSize P hP ν m h h0 ω ≤ η) :
    let B := Blocks.normalizedUpperBlock P hP ν m h h0 ω
    ContDiff ℝ 1 B ∧
    ContDiff ℝ 1 (fun x => comparisonOrient adjoint (B x)) ∧
      ∀ i j x, x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ m) →
        ‖fderiv ℝ (fun y => comparisonOrient adjoint (B y) i j) x‖ ≤
          ((d : ℝ) * η) / ((3 : ℝ) ^ m) := by
  intro B
  let k := m + 3
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ k)
  let F := ShellField.scale (effectiveDiffusivity P hP m ν : ℝ)⁻¹
    (shellIncrement ω (m + h0) (m + h))
  have hBF : B = F := Blocks.normalizedUpperBlock_eq_shellField P hP ν m h h0 ω
  have hB : ContDiff ℝ 1 B := hBF.symm ▸ (F.contDiff_two.of_le (by norm_num))
  have hder : fderiv ℝ B = F.deriv := by
    rw [hBF]
    exact funext fun x => (F.hasFDerivAt x).fderiv
  have hbdd : BddAbove (Set.range fun x : Q => ShellField.matrixDerivativeNorm (fderiv ℝ B x.1)) := by
    refine ⟨localCubeDerivNorm k (ShellField.translate 0 F), ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [hder]
    exact matrixDerivativeNorm_deriv_le_localCubeDerivNorm_at 0 k F
      ((Gridholder.gridholder_cubeSetAt_eq_openCube 0 k).symm ▸ x.2)
  have hscaled (x : Vec d) (hx : x ∈ Q) :
      (3 : ℝ) ^ k * ShellField.matrixDerivativeNorm (fderiv ℝ B x) ≤ η := by
    refine (mul_le_mul_of_nonneg_left (le_ciSup hbdd ⟨x, hx⟩) (by positivity)).trans ?_
    apply le_trans _ hsize
    change _ ≤ _ + (3 : ℝ) ^ (2 * k) * ⨆ y : Q,
      ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ B) y.1)
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (Real.iSup_nonneg fun _ => ShellField.matrixSecondDerivativeNorm_nonneg _))
  have hside : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) (by dsimp only [k]; omega)
  have hsub : openCube (0 : Vec d) ((3 : ℝ) ^ m) ⊆ Q := by
    change openCube (0 : Vec d) _ ⊆ openCube 0 _
    rw [Classical.openCube_eq_supBall 0 (by positivity), Classical.openCube_eq_supBall 0 (by positivity)]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right hside (by norm_num))
  have hnorm (x : Vec d) (hx : x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ m)) :
      ‖fderiv ℝ B x‖ ≤ ((d : ℝ) * η) / ((3 : ℝ) ^ m) := by
    refine (norm_le_dim_mul_matrixDerivativeNorm _).trans ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hside (ShellField.matrixDerivativeNorm_nonneg _)).trans
      (hscaled x (hsub hx))
  refine ⟨hB, ?_, ?_⟩
  · cases adjoint with
    | false => exact hB
    | true =>
      apply contDiff_pi.mpr
      intro i
      apply contDiff_pi.mpr
      intro j
      exact contDiff_pi.mp (contDiff_pi.mp hB j) i
  · intro i j x hx
    have H (s t : Fin d) := (energy_coordinate_fderiv_le ((hB.differentiable one_ne_zero) x) s t).trans
      (hnorm x hx)
    cases adjoint
    · exact H i j
    · exact H j i

end SpontaneousStochasticity.Energy
