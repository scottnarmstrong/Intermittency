module

public import AZCondensed.Frozen.Defs.observationVector
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.TwoLevel.StartupB.Equation
import AZCondensed.TwoLevel.StartupB.Maximum
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Model.Solution.InteriorRepresentative
import Algsuperdiff.Section5.Support.VecGauge
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceGradient

/-! # A deterministic bound on a fixed observation of affine harmonic data -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.TwoLevel

variable {d : ℕ}

private theorem startup_observation_neighborhood_subset {n m : ℤ} (hm : n + 2 ≤ m)
    {z y : Vec d} (hy : y ∈ cube z (m - 2)) :
    {x | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6} ⊆ cube z m := by
  intro x hx
  rw [Prelim.mem_cube_iff_coord] at hy ⊢
  intro i
  have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show n ≤ m - 2 by omega)
  have he : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
    rw [show m = 2 + (m - 2) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have h := abs_sub_le (x i) (y i) (z i)
  have hl : (0 : ℝ) < 3 ^ (m - 2) := by positivity
  linarith only [h, hx i, hy i, hp, he, hl]

/-- Each observation vector is uniformly bounded in the realization of the shells
when the scale and the observation cell are fixed. -/
theorem startup_observation_bounded_of_inputs [NeZero d]
    (e_max_general_observation :
      let observationNeighborhood (y : Vec d) (n : ℤ) : Set (Vec d) :=
        {x | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
        C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K)))
    (M : ABKModel d) (n m : ℤ) (z y e' : Vec d) (hm : n + 2 ≤ m)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (hyz : y ∈ cube z (m - 2)) (he' : Book.Ch02.vecNorm e' = 1) (obs : Observation d n) :
    ∃ C > 0, ∀ ω, Book.Ch02.vecNorm (observationVector M n e' obs z m y ω) ≤ C := by
  obtain ⟨K, hK, hobs⟩ := e_max_general_observation
  let U := cube z m
  let W : Set (Vec d) := {x | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
  have hWU : W ⊆ U := startup_observation_neighborhood_subset hm hyz
  have hcell : cube y n ⊆ U := by
    intro x hx
    apply hWU
    intro i
    have hh := Prelim.mem_cube_iff_coord.1 hx i
    have hp : (0 : ℝ) < 3 ^ n := by positivity
    linarith only [hh, hp]
  let B := (d : ℝ) * (‖z‖ + (3 : ℝ) ^ m / 2)
  have hB : 0 ≤ B := by positivity
  refine ⟨1 + Real.sqrt d * (K * (3 : ℝ) ^ (-n) * (2 * B)), by positivity, fun ω ↦ ?_⟩
  apply (Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm _).trans
  refine (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  let e : Vec d := Pi.single i 1
  let F := shrinkingAverageLimit (harmonicCubeFun M z m ω e)
  obtain ⟨v, hv, hvg, _, _⟩ := startup_h1_cube M z m ω e
  obtain ⟨hc, hrep⟩ := harmonicCubeFun_continuousRepresentative M z m ω e
  have heq : v.toFun =ᵐ[volume.restrict U] F := hv.trans hrep.symm
  let v' : H1Function U :=
    { toFun := F
      grad := v.grad
      memL2 := by
        change eLpNorm F 2 (volume.restrict U) < ⊤
        rw [← eLpNorm_congr_ae heq]
        exact v.memL2
      gradMemL2 := v.gradMemL2
      hasWeakGradient := fun k ↦
        Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HasWeakPartialDerivOn.congr_ae
          (v.hasWeakGradient k) heq.symm }
  have hF (x : Vec d) (hx : x ∈ W) : |F x| ≤ B := by
    have h := startup_harmonic_uniform_bound M z m ω e x (hWU hx)
    have he : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ by
      by_cases hj : j = i
      · simp [e, hj]
      · simp [e, hj]
    exact h.trans (mul_le_of_le_one_right hB he)
  have hne : (F '' W).Nonempty := ⟨F y, ⟨y, (fun _ ↦ by simp only [sub_self, abs_zero]; positivity), rfl⟩⟩
  have hSup : sSup (F '' W) ≤ B := csSup_le hne fun _ ⟨x, hx, hr⟩ ↦
    hr ▸ (le_abs_self _).trans (hF x hx)
  have hInf : -B ≤ sInf (F '' W) := le_csInf hne fun _ ⟨x, hx, hr⟩ ↦
    hr ▸ (abs_le.1 (hF x hx)).1
  have hosc : sSup (F '' W) - sInf (F '' W) ≤ 2 * B := by linarith only [hSup, hInf]
  have hgrad : volumeAverageVec (cube y n) v'.grad =
      volumeAverageVec (cube y n) (harmonicCubeGrad M z m ω e) := by
    funext j
    unfold volumeAverageVec volumeAverage
    congr 1
    apply integral_congr_ae
    exact (ae_restrict_of_ae_restrict_of_subset hcell hvg).mono fun x hx ↦ congrFun hx j
  have hzero : (0 : Vec d) ∈ cube 0 0 := by
    rw [Prelim.mem_cube_iff_coord]
    simp
  have hrbase : (3 : ℝ) ^ (n - 2) < 3 ^ (n - 1) :=
    zpow_lt_zpow_right₀ (by norm_num) (by omega)
  rw [Real.norm_eq_abs]
  cases obs with
  | none =>
    have h := hobs n m z y e' hm hz hy hyz he' _ 0 hrbase le_rfl hzero v' hc
    simp only [observationVector, observationValue, hgrad] at h ⊢
    exact ((le_max_left _ _).trans h).trans (by
      change K * (3 : ℝ) ^ (-n) * (sSup (F '' W) - sInf (F '' W)) ≤ _
      gcongr)
  | some rv =>
    have h := hobs n m z y e' hm hz hy hyz he' rv.val.1 rv.val.2
      rv.property.1 rv.property.2.1 rv.property.2.2 v' hc
    have hr : 0 < rv.val.1 := (zpow_pos (by norm_num) _).trans rv.property.1
    simp only [observationVector, observationValue, abs_div, abs_of_pos hr]
    exact ((le_max_right _ _).trans h).trans (by
      change K * (3 : ℝ) ^ (-n) * (sSup (F '' W) - sInf (F '' W)) ≤ _
      gcongr)

end AZCondensed.TwoLevel
