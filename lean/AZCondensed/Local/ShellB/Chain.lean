module

public import AZCondensed.Local.ShellB.ComparisonData
public import AZCondensed.Frozen.Defs.rotCube
public import Algsuperdiff.Section4.Support.AffineExcess
public import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicWeak
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-! The finite chain ending in the surrounding Dirichlet cube. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (norm_le_vecNorm IsWeaklyHarmonicOn)
open scoped ENNReal

namespace AZCondensed.Local

variable {d : ℕ}

private theorem shellB_cube_eq_ball [NeZero d] (x : Vec d) (i : ℤ) :
    cube x i = Metric.ball x ((3 : ℝ) ^ i / 2) := by
  ext y
  rw [Prelim.mem_cube_iff_coord, Metric.mem_ball,
    dist_pi_lt_iff (by positivity : 0 < (3 : ℝ) ^ i / 2)]
  simp only [Real.dist_eq]
  rw [show (1 / 2 : ℝ) * (3 : ℝ) ^ i = (3 : ℝ) ^ i / 2 by ring]

private theorem shellB_cube_chain_margin [NeZero d] (x : Vec d) (i : ℤ)
    (y : Vec d) (hy : y ∈ cube x (i - 1)) (z : Vec d) (hz : z ∈ frontier (cube x i)) :
    (3 : ℝ) ^ (i - 2) ≤ Book.Ch02.vecNorm (y - z) := by
  rw [shellB_cube_eq_ball, Metric.mem_ball] at hy
  rw [shellB_cube_eq_ball] at hz
  have hz' := Metric.frontier_ball_subset_sphere hz
  rw [Metric.mem_sphere] at hz'
  have h := dist_triangle z y x
  rw [hz', dist_comm z y, dist_eq_norm y z] at h
  have hpos := zpow_pos (by norm_num : (0 : ℝ) < 3) i
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)] at hy ⊢
  norm_num at hy ⊢
  exact (by linarith : (3 : ℝ) ^ i / 9 ≤ ‖y - z‖).trans (norm_le_vecNorm _)

private theorem shellB_near_top_oscillation (x z : Vec d) (j m : ℤ)
    (hj : m - 2 ≤ j) (hsub : cube x j ⊆ cube z m) {w : Vec d → ℝ}
    (hw : MemLp w 2 (volume.restrict (cube z m))) :
    oscillationScaled j (cube x j) w ≤
      (9 * Real.sqrt ((9 : ℝ) ^ d)) * ((3 : ℝ) ^ (-m) * normalizedL2On (cube z m) w) := by
  let S := cube x j
  let W := cube z m
  have hS : IsOpen S ∧ Bornology.IsBounded S ∧ S.Nonempty := Model.cube_isDomain x j
  have hSpos : 0 < volume S := hS.1.measure_pos volume hS.2.2
  have hSfin : volume S ≠ ⊤ := hS.2.1.measure_lt_top.ne
  have hSreal : 0 < (volume S).toReal := ENNReal.toReal_pos hSpos.ne' hSfin
  have hWreal : 0 < (volume W).toReal := by
    change 0 < (volume (cube z m)).toReal
    rw [Prelim.volume_cube_toReal]
    positivity
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSfin
  have hwS : MemLp w 2 (volume.restrict S) := hw.mono_measure (Measure.restrict_mono_set _ hsub)
  have hc := normalizedL2On_sub_average_le_sub_const hSpos hSfin
    (hwS.integrable (by norm_num)) hwS.integrable_sq (0 : ℝ)
  simp only [sub_zero] at hc
  have hvol := normalizedL2On_le_of_subset hsub hWreal hSreal hw.integrable_sq
  have hpow : (3 : ℝ) ^ (m - j) ≤ 9 :=
    (zpow_le_zpow_right₀ (by norm_num) (show m - j ≤ (2 : ℤ) by omega)).trans_eq (by norm_num)
  have hratio : Real.sqrt ((volume W).toReal / (volume S).toReal) ≤ Real.sqrt ((9 : ℝ) ^ d) := by
    change Real.sqrt ((volume (cube z m)).toReal / (volume (cube x j)).toReal) ≤ _
    rw [Prelim.volume_cube_toReal, Prelim.volume_cube_toReal, ← div_pow,
      ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    exact Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) hpow _)
  have hscale : (3 : ℝ) ^ (-j) ≤ 9 * (3 : ℝ) ^ (-m) := by
    calc
      _ = (3 : ℝ) ^ (m - j) * (3 : ℝ) ^ (-m) := by
        rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
        congr 1
        omega
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
  unfold oscillationScaled
  refine (mul_le_mul_of_nonneg_left (hc.trans hvol) (by positivity)).trans ?_
  refine (mul_le_mul hscale (mul_le_mul_of_nonneg_right hratio (normalizedL2On_nonneg _ _))
    (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)) (by positivity)).trans_eq ?_
  ring

section
variable (d : ℕ) [NeZero d]

variable (e_local_split_chain :
  ∃ C : ℝ, 0 < C ∧
  ∀ (a b : ℤ), a ≤ b →
  ∀ (R : ℤ → Matrix.orthogonalGroup (Fin d) ℝ) (z : ℤ → Vec d),
  (∀ j ∈ Finset.Ioc a b, rotCube (R (j - 1)).1 (z (j - 1)) (j - 1) ⊆ rotCube (R j).1 (z j) j) →
  (∀ j ∈ Finset.Ioc a b, ∀ x ∈ rotCube (R (j - 1)).1 (z (j - 1)) (j - 1),
    ∀ y ∈ frontier (rotCube (R j).1 (z j) j), (3 : ℝ) ^ (j - 2) ≤ Book.Ch02.vecNorm (x - y)) →
  ∀ (u : Vec d → ℝ) (v : ℤ → Vec d → ℝ), MemL2On (rotCube (R b).1 (z b) b) u →
  (∀ j ∈ Finset.Ioc a b, MemL2On (rotCube (R j).1 (z j) j) (v j) ∧
    Algsuperdiff.Section3.Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (rotCube (R j).1 (z j) j) (v j)) →
  let r := fun j ↦ (3 : ℝ) ^ (-j) * normalizedL2On (rotCube (R j).1 (z j) j) (fun x ↦ u x - v j x)
  oscillationScaled a (rotCube (R a).1 (z a) a) u ≤
    C * oscillationScaled b (rotCube (R b).1 (z b) b) u + C * ∑ j ∈ Finset.Ioc a b, r j ∧
  affineExcessScaled a (rotCube (R a).1 (z a) a) u ≤
    C * (3 : ℝ) ^ (-(b - a)) * affineExcessScaled b (rotCube (R b).1 (z b) b) u +
      C * ∑ j ∈ Finset.Ioc a b, (3 : ℝ) ^ (-(j - a)) * r j)

include e_local_split_chain in
/-- The interior chain stops two scales below the Dirichlet cube. A volume
comparison with that cube handles the final scales and the chain endpoint. -/
theorem oscillationScaled_le_top_and_chain_of_inputs :
    ∃ C : ℝ, 0 < C ∧ ∀ (z x : Vec d) (m j : ℤ),
      ((x ∈ cube z (m - 2) ∧ j < m) ∨ (x = z ∧ j = m)) →
      ∀ (w : Vec d → ℝ) (v : ℤ → Vec d → ℝ), MemLp w 2 (volume.restrict (cube z m)) →
      (∀ i ∈ Finset.Ioc j (m - 2), MemLp (v i) 2 (volume.restrict (cube x i)) ∧
        Algsuperdiff.Section3.Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (cube x i) (v i)) →
      oscillationScaled j (cube x j) w ≤ C *
        ((3 : ℝ) ^ (-m) * normalizedL2On (cube z m) w +
          ∑ i ∈ Finset.Ioc j (m - 2),
            (3 : ℝ) ^ (-i) * normalizedL2On (cube x i) (fun y ↦ w y - v i y)) := by
  obtain ⟨D, hD, HD⟩ := e_local_split_chain
  let A := 9 * Real.sqrt ((9 : ℝ) ^ d)
  let C := (1 + D) * (1 + A)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro z x m j hx w v hw hv
  let T := (3 : ℝ) ^ (-m) * normalizedL2On (cube z m) w
  let R := ∑ i ∈ Finset.Ioc j (m - 2),
    (3 : ℝ) ^ (-i) * normalizedL2On (cube x i) (fun y ↦ w y - v i y)
  have hT : 0 ≤ T := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hDA : D * A ≤ C := by dsimp [C]; nlinarith
  have hDC : D ≤ C := by dsimp [C]; nlinarith [mul_nonneg hD.le hA]
  have hAC : A ≤ C := by dsimp [C]; nlinarith [mul_nonneg hD.le hA]
  by_cases hj : m - 2 ≤ j
  · have hsub : cube x j ⊆ cube z m := by
      rcases hx with h | ⟨rfl, rfl⟩
      · exact cube_subset_of_mem_inner_two h.1 h.2
      · exact le_rfl
    refine (shellB_near_top_oscillation x z j m hj hsub hw).trans ?_
    exact (mul_le_mul_of_nonneg_right hAC hT).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR) (by dsimp [C]; positivity))
  · have hx' : x ∈ cube z (m - 2) := by
      rcases hx with h | ⟨_, h⟩
      · exact h.1
      · omega
    let b := m - 2
    have hb : b < m := by dsimp [b]; omega
    have hsub := cube_subset_of_mem_inner_two hx' hb
    let I : Matrix.orthogonalGroup (Fin d) ℝ := 1
    have hrot (n : ℤ) : rotCube I.1 x n = cube x n := by
      change rotCube (1 : Mat d) x n = _
      simp only [rotCube, show matVecMul (1 : Mat d) = id from funext Matrix.one_mulVec, Set.image_id]
    have hn (i : ℤ) (_ : i ∈ Finset.Ioc j b) :
        rotCube I.1 x (i - 1) ⊆ rotCube I.1 x i := by
      simp only [hrot]
      apply (Prelim.cube_subset_cube_iff (show i - 1 ≤ i by omega) x x).2
      rw [sub_self, norm_zero, mul_zero, sub_nonneg]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hsep (i : ℤ) (_ : i ∈ Finset.Ioc j b) (y : Vec d) (hy : y ∈ rotCube I.1 x (i - 1))
        (y' : Vec d) (hy' : y' ∈ frontier (rotCube I.1 x i)) : (3 : ℝ) ^ (i - 2) ≤ Book.Ch02.vecNorm (y - y') := by
      simp only [hrot] at hy hy'
      exact shellB_cube_chain_margin x i y hy y' hy'
    have hwb : MemL2On (rotCube I.1 x b) w := by
      rw [hrot]
      exact hw.mono_measure (Measure.restrict_mono_set _ hsub)
    have hv' (i : ℤ) (hi : i ∈ Finset.Ioc j b) :
        MemL2On (rotCube I.1 x i) (v i) ∧
          Algsuperdiff.Section3.Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (rotCube I.1 x i) (v i) := by
      simpa only [hrot] using hv i hi
    have H := (HD j b (by dsimp [b]; omega) (fun _ ↦ I) (fun _ ↦ x)
      hn hsep w v hwb hv').1
    simp only [hrot] at H
    refine H.trans ?_
    have ht := shellB_near_top_oscillation x z b m le_rfl hsub hw
    calc
      _ ≤ D * (A * T) + D * R := add_le_add (mul_le_mul_of_nonneg_left ht hD.le) le_rfl
      _ ≤ C * T + C * R := by
        rw [← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right hDA hT) (mul_le_mul_of_nonneg_right hDC hR)
      _ = _ := by rw [mul_add]

end

end AZCondensed.Local
