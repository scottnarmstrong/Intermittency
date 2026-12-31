module

public import AnomalousScaling.Root.Near.Family
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.Perturb.ScaleComparison
import Homogenization.Geometry.OverlapCube
import Algsuperdiff.Section4.Provider.ExcessDecay.OffGridStabilityGrid

/-!
# Comparing a near subcube with the plus family

The comparison of the weighted errors in AZ §7, lines 328–332.
-/

public section

open Homogenization
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped Pointwise

namespace AnomalousScaling.Root

/-- A triadic cube of scale at most `V.scale + 2` which is near the window `V` belongs to its plus
family. -/
theorem root_nearCube_mem_plus {d : ℕ} (V : Window d)
    {l : ℤ} (hl : l ≤ V.scale + 2) (z : Fin d → ℤ)
    (hnear : V.IsNear (rotCube (V.rot : Mat d) ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) l)) :
    (3 : ℝ) ^ l • (fun i ↦ (z i : ℝ)) ∈ V.family .plus l := by
  let Q : TriadicCube d := ⟨l, z⟩
  let P := ancestorCube (V.scale + 2 - l).toNat Q
  have hP : P.scale = V.scale + 2 := by
    change (ancestorCube (V.scale + 2 - l).toNat Q).scale = _
    rw [ancestorCube_scale]
    change l + ((V.scale + 2 - l).toNat : ℤ) = V.scale + 2
    omega
  have hsub := interior_mono (cubeSet_subset_cubeSet_ancestorCube (V.scale + 2 - l).toNat Q)
  rw [ScalarOverlap.interior_cubeSet_eq_openCubeSet, ScalarOverlap.interior_cubeSet_eq_openCubeSet, openCubeSet_eq_cube,
    openCubeSet_eq_cube] at hsub
  change cube ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) l ⊆
    cube ((3 : ℝ) ^ P.scale • fun i ↦ (P.index i : ℝ)) P.scale at hsub
  rw [hP] at hsub
  refine ⟨hl, ⟨z, rfl⟩, P.index, hsub, ?_⟩
  obtain ⟨y, hyQ, hyV⟩ := hnear
  exact ⟨y, Set.image_mono hsub hyQ, hyV⟩

/-- On a near triadic cube below the root, the (1/8)-error is controlled by the
(s₀)-error of the plus family with the scale factor (3^{s₀(c-l)}). -/
theorem root_homogErrorS_le_plus_family {d : ℕ} [NeZero d] {s₀ : ℝ}
    (hs₀ : 0 < s₀) (hs₀' : s₀ ≤ 1 / 32) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Window d) (l : ℤ), l < V.scale → ∀ (z : Fin d → ℤ),
      let x : Vec d := (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)
      let Q := rotCube (V.rot : Mat d) x l
      V.IsNear Q → ∀ (a : CoeffField d), IsUniformlyElliptic Q a →
        ∀ σ : ℝ, 0 < σ →
          Summable (fun k ↦ V.errorWeight .plus s₀ k *
            sSup ((fun U ↦ coarseJ U a σ) '' V.cubeFamily .plus k)) →
          homogErrorS (1 / 8) (V.rot : Mat d) x l a σ ≤
            C * (3 : ℝ) ^ (s₀ * ((V.scale - l : ℤ) : ℝ)) * V.error .plus s₀ a σ := by
  let D := (1 - (3 : ℝ) ^ (-(2 * (1 / 8 : ℝ)))) / (1 - (3 : ℝ) ^ (-(2 * s₀)))
  have ht : (0 : ℝ) < 1 / 8 := by norm_num
  have hdiscount {t : ℝ} (ht : 0 < t) : 0 < 1 - (3 : ℝ) ^ (-(2 * t)) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hD : 0 < D := div_pos (hdiscount ht) (hdiscount hs₀)
  refine ⟨Real.sqrt D, Real.sqrt_pos.2 hD, ?_⟩
  intro V l hl z x Q hnear a ha σ hσ hsum
  have hlt : l ≤ V.scale + 2 := by omega
  have hmem : Q ∈ V.cubeFamily .plus l := ⟨x, root_nearCube_mem_plus V hlt z hnear, rfl⟩
  have hcomp := homogErrorS_sq_le_familyError_sq (V.isWeightedFamily .plus hs₀ hs₀')
    (V.isSubdivisionClosed (F := .plus) (by decide)) hlt V.rot.2 hmem ha hσ hs₀
    (hs₀'.trans (by norm_num : (1 / 32 : ℝ) ≤ 1 / 8))
    (fun k hk ↦ ite_eq_left (show k ≤ Flavor.plus.top V.scale from hk)) hsum
  have he : 0 ≤ V.error .plus s₀ a σ := Real.sqrt_nonneg _
  have hxpos : 0 ≤ Real.sqrt D * (3 : ℝ) ^ (s₀ * ((V.scale - l : ℤ) : ℝ)) *
      V.error .plus s₀ a σ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by norm_num) _)) he
  refine le_of_pow_le_pow_left₀ two_ne_zero hxpos ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hD.le,
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  rw [Nat.cast_ofNat, show s₀ * ((V.scale - l : ℤ) : ℝ) * (2 : ℝ) = 2 * s₀ * ((V.scale - l : ℤ) : ℝ) by ring]
  exact hcomp

end AnomalousScaling.Root
