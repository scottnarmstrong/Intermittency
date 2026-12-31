module

public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.sigmaBar
public import Algsuperdiff.Section4.Support.Dirichlet
public import AZCondensed.Prelim.Cubes.Volume
import AZCondensed.Prelim.DirichletMap.Boundary
public import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section5.Support.CubeCarrier

/-! # Harmonic comparators on the concentric cubes of the iteration. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section5.Support
open scoped ENNReal

namespace AZCondensed.Local.Iteration

variable {d : ℕ}

theorem concentric_cube_subset (x : Vec d) {i j : ℤ} (h : i ≤ j) :
    cube x i ⊆ cube x j :=
  (Prelim.cube_subset_cube_iff h x x).2 (by
    simp only [sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) h)

theorem coarseShellAverage_skew (x : Vec d) (j L : ℤ) (ω : ℤ → ShellField d) :
    matTranspose (coarseShellAverage x j L ω) = -coarseShellAverage x j L ω := by
  ext i k
  change volumeAverage (cube x j) (fun y ↦ Cutoff.finiteShellIncrement ω (min j L) L y k i) =
    -volumeAverage (cube x j) (fun y ↦ Cutoff.finiteShellIncrement ω (min j L) L y i k)
  have he : (fun y ↦ Cutoff.finiteShellIncrement ω (min j L) L y k i) =
      fun y ↦ -Cutoff.finiteShellIncrement ω (min j L) L y i k := by
    funext y
    exact congrFun (congrFun (Cutoff.finiteShellIncrement_skew ω (min j L) L y) i) k
  rw [he, volumeAverage, volumeAverage, integral_neg, mul_neg]

/-- Lemma 3.7 (constant skew). The constant mean shift at scale j leaves the restricted equation
unchanged. -/
theorem shifted_equation_on_concentric_cube (M : ABKModel d) (x : Vec d) (b L j : ℤ)
    (hj : j ≤ b) (ω : ℤ → ShellField d)
    (u : H1Function (cube x b)) (g : Vec d → Vec d)
    (hu : IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube x b) u g) :
    IsDivFormWeakSolutionOn (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω)
      (cube x j) (u.restrict (Model.cube_isDomain x j).1 (concentric_cube_subset x hj)) g :=
  isDivFormWeakSolutionOn_sub_const_of_skew (coarseShellAverage_skew x j L ω)
    (isDivFormWeakSolutionOn_restrict (Model.cube_isDomain x j).1 (concentric_cube_subset x hj) hu)

/-- Lemma 3.7 (truncated comparator). A constant comparator at unit truncated error costs at most a
dimensional multiple of the outer oscillation; otherwise choose the harmonic Dirichlet replacement. -/
theorem exists_truncated_harmonic_comparator (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (j : ℤ) (u : H1Function (cube x j))
      (ε : ℝ), ε ≤ 1 →
      ∃ v : H1Function (cube x (j - 2)),
        IsWeaklyHarmonicOn (cube x (j - 2)) v ∧
        (ε = 1 → v.toFun = (fun _ ↦ volumeAverage (cube x j) u.toFun) ∧
          (3 : ℝ) ^ (-(j - 2)) * normalizedL2On (cube x (j - 2)) (fun y ↦ u y - v y) ≤
            C * ε * oscillationScaled j (cube x j) u.toFun) ∧
        (ε < 1 → HasZeroTraceDifferenceOn (cube x (j - 2))
          (u.restrict (Model.cube_isDomain x (j - 2)).1 (concentric_cube_subset x (by omega))) v) := by
  refine ⟨9 * Real.sqrt ((9 : ℝ) ^ d), by positivity, ?_⟩
  intro x j u ε hε
  let Q := cube x (j - 2)
  have hQ : IsOpenBoundedConvexDomain Q := isOpenBoundedConvexDomain_cubeSetAt x (j - 2)
  have hsub : Q ⊆ cube x j := concentric_cube_subset x (by omega)
  rcases hε.eq_or_lt with rfl | hε
  · let v := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ
      (contDiff_const (c := volumeAverage (cube x j) u.toFun))
    have hvg : ∀ y, v.grad y = 0 := by
      intro y
      ext k
      change fderiv ℝ (fun _ : Vec d ↦ volumeAverage (cube x j) u.toFun) y (basisVec k) = 0
      simp
    refine ⟨v, ?_, ?_, by simp⟩
    · intro φ
      simp only [hvg, vecDot_zero_left, integral_zero]
    · intro _
      refine ⟨rfl, ?_⟩
      have : IsFiniteMeasure (volume.restrict (cube x j)) :=
        isFiniteMeasure_restrict.2 (Model.cube_isDomain x j).2.1.measure_lt_top.ne
      have hres : MemLp (fun y ↦ u y - volumeAverage (cube x j) u.toFun) 2
          (volume.restrict (cube x j)) := u.memL2.sub (memLp_const _)
      have h := normalizedL2On_le_of_subset hsub
        (by rw [Prelim.volume_cube_toReal]; positivity)
        (by change 0 < (volume (cube x (j - 2))).toReal; rw [Prelim.volume_cube_toReal]; positivity)
        hres.integrable_sq
      have hratio : (volume (cube x j)).toReal / (volume Q).toReal = (9 : ℝ) ^ d := by
        change _ / (volume (cube x (j - 2))).toReal = _
        rw [Prelim.volume_cube_toReal, Prelim.volume_cube_toReal, ← div_pow,
          ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
        norm_num
      rw [hratio] at h
      change (3 : ℝ) ^ (-(j - 2)) * normalizedL2On Q
        (fun y ↦ u y - volumeAverage (cube x j) u.toFun) ≤ _
      calc
        _ ≤ (3 : ℝ) ^ (-(j - 2)) * (Real.sqrt ((9 : ℝ) ^ d) *
            normalizedL2On (cube x j) (fun y ↦ u y - volumeAverage (cube x j) u.toFun)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by
          rw [oscillationScaled, show -(j - 2) = 2 + -j by omega,
            zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
          norm_num
          ring
  · let f := u.restrict hQ.isOpen hsub
    have hI : IsUniformlyElliptic Q (fun _ ↦ (1 : Mat d)) := by
      refine ⟨fun i k ↦ memLp_top_const _, 1, one_pos, ae_of_all _ fun _ ζ ↦ le_of_eq ?_⟩
      change 1 * vecNormSq ζ = vecDot ζ ((1 : Mat d).mulVec ζ)
      rw [Matrix.one_mulVec, one_mul, vecNormSq]
    obtain ⟨v, ⟨w, hw⟩, _⟩ := DirichletMap.exists_harmonic_boundary_correction hQ hI f
    refine ⟨v.toH1, ?_, fun h ↦ (hε.ne h).elim, fun _ ↦ ?_⟩
    · intro φ
      have hv := v.isHarmonic.2 φ
      simpa only [show ∀ z : Vec d, matVecMul (1 : Mat d) z = z from Matrix.one_mulVec] using hv
    · refine ⟨-w, ?_, ?_⟩
      · intro y
        rw [hw, H1Function.add_toFun]
        change f y = f y + w.toH1Function y + (-1 : ℝ) * w.toH1Function y
        ring
      · intro y
        rw [hw, H1Function.add_grad]
        change f.grad y = f.grad y + w.toH1Function.grad y + (-1 : ℝ) • w.toH1Function.grad y
        simp

end AZCondensed.Local.Iteration
