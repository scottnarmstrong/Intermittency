module

public import AZCondensed.Frozen.Defs.observationVector
import AZCondensed.Model.Solution.SlopeLinearity
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Prelim.DirichletMap.Linearity
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section5.Support.Representative

/-! Linearity of the gradient and increment observations. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Model

variable {d : ℕ}

private theorem observation_grad_linear (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (c : ℝ) (ξ η : Vec d) :
    harmonicCubeGrad M z m ω (c • ξ + η) =ᵐ[volume.restrict (cube z m)]
      fun x ↦ c • harmonicCubeGrad M z m ω ξ x + harmonicCubeGrad M z m ω η x := by
  have := neZero_of_model M
  let U := cube z m
  have hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(cube_isDomain z m).1, (cube_isDomain z m).2.1⟩
  let a := coeffField M.nu m ω
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2
  let w (ζ : Vec d) := solutionZeroTrace U hU a ha ζ 0
  let G := (hilbertVectorL2ToVectorL2 (U := U)).comp ZeroTraceSobolev.gradient
  have h := (DirichletMap.solution_smul_add hU ha c ξ η 0 0).1
  rw [smul_zero, zero_add] at h
  change w (c • ξ + η) = c • w ξ + w η at h
  change (fun x ↦ c • ξ + η + G (w (c • ξ + η)) x) =ᵐ[_]
    fun x ↦ c • (ξ + G (w ξ) x) + (η + G (w η) x)
  rw [h, map_add, map_smul]
  filter_upwards [Lp.coeFn_add (c • G (w ξ)) (G (w η)), Lp.coeFn_smul c (G (w ξ))]
    with x h₁ h₂
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_add]
  abel

private theorem observation_grad_memLp (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    MemLp (harmonicCubeGrad M z m ω ξ) 2 (volume.restrict (cube z m)) := by
  let : IsFiniteMeasure (volume.restrict (cube z m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain z m).2.1.measure_lt_top.ne
  exact (memLp_const ξ).add (Lp.memLp _)

private theorem observation_average_linear (M : ABKModel d) (z y : Vec d) (m n : ℤ)
    (ω : ℤ → ShellField d) (hsub : cube y n ⊆ cube z m) (c : ℝ) (ξ η : Vec d) :
    volumeAverageVec (cube y n) (harmonicCubeGrad M z m ω (c • ξ + η)) =
      c • volumeAverageVec (cube y n) (harmonicCubeGrad M z m ω ξ) +
      volumeAverageVec (cube y n) (harmonicCubeGrad M z m ω η) := by
  let : IsFiniteMeasure (volume.restrict (cube y n)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain y n).2.1.measure_lt_top.ne
  have hint (ζ : Vec d) (i : Fin d) : Integrable
      (fun x ↦ harmonicCubeGrad M z m ω ζ x i) (volume.restrict (cube y n)) :=
    (((memLp_pi_iff.mp (observation_grad_memLp M z m ω ζ)) i).mono_measure
      (Measure.restrict_mono hsub le_rfl)).integrable one_le_two
  funext i
  have hae : harmonicCubeGrad M z m ω (c • ξ + η) =ᵐ[volume.restrict (cube y n)]
      fun x ↦ c • harmonicCubeGrad M z m ω ξ x + harmonicCubeGrad M z m ω η x :=
    ae_mono (Measure.restrict_mono hsub le_rfl) (observation_grad_linear M z m ω c ξ η)
  change (volume (cube y n)).toReal⁻¹ * (∫ x in cube y n, harmonicCubeGrad M z m ω (c • ξ + η) x i) =
    c * ((volume (cube y n)).toReal⁻¹ * ∫ x in cube y n, harmonicCubeGrad M z m ω ξ x i) +
      (volume (cube y n)).toReal⁻¹ * ∫ x in cube y n, harmonicCubeGrad M z m ω η x i
  rw [integral_congr_ae (hae.mono fun x hx ↦ congrFun hx i)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add ((hint ξ i).const_mul c) (hint η i), integral_const_mul]
  ring

private theorem observation_point_linear (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (c : ℝ) (ξ η : Vec d) {x : Vec d} (hx : x ∈ cube z m) :
    shrinkingAverageLimit (harmonicCubeFun M z m ω (c • ξ + η)) x =
      c * shrinkingAverageLimit (harmonicCubeFun M z m ω ξ) x +
      shrinkingAverageLimit (harmonicCubeFun M z m ω η) x := by
  let u := fun ζ ↦ shrinkingAverageLimit (harmonicCubeFun M z m ω ζ)
  have hc := harmonicCubeFun_continuousRepresentative M z m ω
  have hae : u (c • ξ + η) =ᵐ[volume.restrict (cube z m)] fun x ↦ c * u ξ x + u η x := by
    filter_upwards [(hc (c • ξ + η)).2, (hc ξ).2, (hc η).2,
      harmonicCubeFun_lin M z m ω c ξ η] with x h₁ h₂ h₃ h₄
    dsimp only [u]
    rw [h₁, h₂, h₃, h₄]
  exact Algsuperdiff.Section5.Support.eqOn_of_ae_eq_of_continuousOn (cube_isDomain z m).1 hae
    (hc (c • ξ + η)).1 ((continuousOn_const.mul (hc ξ).1).add (hc η).1) hx

private theorem observation_cell_subset {z y : Vec d} {m n : ℤ} (hmn : n + 2 ≤ m)
    (hy : y ∈ cube z (m - 2)) : cube y n ⊆ cube z m := by
  intro x hx
  rw [Prelim.mem_cube_iff_coord] at hx hy ⊢
  intro i
  have hn : (3 : ℝ) ^ n ≤ 3 ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hm : (3 : ℝ) ^ m = 3 ^ (m - 2) * 9 := by
    rw [show m = m - 2 + 2 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hp : (0 : ℝ) < 3 ^ (m - 2) := by positivity
  calc
    |x i - z i| = |(x i - y i) + (y i - z i)| := by congr 1; ring
    _ ≤ |x i - y i| + |y i - z i| := abs_add_le _ _
    _ < (1 / 2) * (3 : ℝ) ^ m := by linarith [hx i, hy i]

private theorem observation_endpoints {z y e' υ : Vec d} {m n : ℤ} {r : ℝ}
    (hmn : n + 2 ≤ m) (hy : y ∈ cube z (m - 2)) (hυ : υ ∈ cube 0 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    (he : vecNormSq e' = 1) :
    y + (3 : ℝ) ^ n • υ ∈ cube z m ∧
      y + (3 : ℝ) ^ n • υ + r • e' ∈ cube z m := by
  constructor
  · apply observation_cell_subset hmn hy
    rw [Prelim.mem_cube_iff_coord] at hυ ⊢
    intro i
    simp only [Pi.zero_apply, sub_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left] at *
    rw [abs_mul, abs_of_pos (by positivity : 0 < (3 : ℝ) ^ n), mul_comm]
    exact mul_lt_mul_of_pos_right (by simpa using hυ i) (by positivity)
  · rw [Prelim.mem_cube_iff_coord] at hy hυ ⊢
    intro i
    have hei : |e' i| ≤ 1 := by
      have h := Finset.single_le_sum (f := fun j ↦ e' j * e' j)
        (fun j _ ↦ mul_self_nonneg (e' j)) (Finset.mem_univ i)
      change (∑ j, e' j * e' j) = 1 at he
      rw [he] at h
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hn : (3 : ℝ) ^ n ≤ 3 ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hnr : (3 : ℝ) ^ (n - 1) ≤ 3 ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hm : (3 : ℝ) ^ m = 3 ^ (m - 2) * 9 := by
      rw [show m = m - 2 + 2 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      norm_num
    have hp : (0 : ℝ) < 3 ^ (m - 2) := by positivity
    have hnp : (0 : ℝ) < 3 ^ n := by positivity
    have hrp : 0 < r := (zpow_pos (by norm_num) _).trans hr.1
    have hv : (3 : ℝ) ^ n * |υ i| < (3 : ℝ) ^ n * (1/2) := by
      apply mul_lt_mul_of_pos_left _ hnp
      simpa using hυ i
    have hre : r * |e' i| ≤ r := by simpa using mul_le_mul_of_nonneg_left hei hrp.le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      |y i + 3 ^ n * υ i + r * e' i - z i| =
          |(y i - z i) + 3 ^ n * υ i + r * e' i| := by congr 1; ring
      _ ≤ |(y i - z i) + 3 ^ n * υ i| + |r * e' i| := abs_add_le _ _
      _ ≤ |y i - z i| + |3 ^ n * υ i| + |r * e' i| :=
        add_le_add_left (abs_add_le _ _) _
      _ < (1 / 2) * (3 : ℝ) ^ m := by
        rw [abs_mul, abs_mul, abs_of_pos hnp, abs_of_pos hrp, hm]
        linarith [hy i, hr.2]

/-- Equation (3.26). The vector of the observations of the coordinate solutions represents the
scalar gradient or increment observation of the solution with arbitrary slope. -/
theorem observationVector_dot (M : ABKModel d) (n m : ℤ) (hmn : n + 2 ≤ m)
    (z y e' : Vec d)
    (_hz : ∃ i : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun k ↦ (i k : ℝ))
    (_hyGrid : ∃ i : Fin d → ℤ, y = (3 : ℝ) ^ n • fun k ↦ (i k : ℝ))
    (hy : y ∈ cube z (m - 2)) (obs : Observation d n)
    (he : obs.isSome → vecNormSq e' = 1) (ω : ℤ → ShellField d) (ξ : Vec d) :
    vecDot (observationVector M n e' obs z m y ω) ξ =
      observationValue n e' obs y
        (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ)) (harmonicCubeGrad M z m ω ξ) := by
  classical
  let A (ζ : Vec d) := observationValue n e' obs y
    (shrinkingAverageLimit (harmonicCubeFun M z m ω ζ)) (harmonicCubeGrad M z m ω ζ)
  have hA (c : ℝ) (α β : Vec d) : A (c • α + β) = c * A α + A β := by
    cases obs with
    | none =>
      change vecDot e' (volumeAverageVec (cube y n) (harmonicCubeGrad M z m ω (c • α + β))) = _
      rw [observation_average_linear M z y m n ω (observation_cell_subset hmn hy),
        vecDot_add_right, vecDot_smul_right]
      rfl
    | some rv =>
      obtain ⟨h₁, h₂⟩ := observation_endpoints hmn hy rv.2.2.2 ⟨rv.2.1, rv.2.2.1⟩ (he rfl)
      simp only [A, observationValue]
      rw [observation_point_linear M z m ω c α β h₁, observation_point_linear M z m ω c α β h₂]
      ring
  have h0 : A 0 = 0 := by
    have h := hA 1 0 0
    simp only [smul_zero, zero_add, one_mul] at h
    linarith
  let L : Vec d →ₗ[ℝ] ℝ :=
    { toFun := A
      map_add' := fun a b ↦ by simpa only [one_smul, one_mul] using hA 1 a b
      map_smul' := fun c a ↦ by simpa only [add_zero, h0, RingHom.id_apply, smul_eq_mul] using hA c a 0 }
  have hξ : ξ = ∑ i, ξ i • (Pi.single i 1 : Vec d) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  change (∑ i, L (Pi.single i 1) * ξ i) = L ξ
  conv_rhs => rw [hξ]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end AZCondensed.Model
