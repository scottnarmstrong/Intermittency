module

public import AnomalousScaling.Prelim.Defs.Weighted
public import Homogenization.CoarseGraining.Definitions
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Perturb.SmoothFamily
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Shared.CubeFamily
import Algsuperdiff.Section5.Support.VecGauge

/-!
# Smooth skew perturbations of the error of one cube

AZ Lemma `l.pre.perturb`(b.1) with `U = G = Q` and the family of all triadic subcubes of `Q`
with the weights of `ℰ_s(Q)`, as used for `(e.loc.moments)`
(`sections/12-local-stability.tex:307`) and in `sections/13-first-order.tex:244-245`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- AZ Lemma `l.pre.perturb`(b.1) for one cube `Q = x + □_l`, with `U = G = Q`. -/
theorem exists_homogErrorS_add_smooth_skew_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (l : ℤ) (s σ : ℝ), 0 < s → s ≤ 1 / 32 → 0 < σ →
      ∀ (a : CoeffField d) (K : Vec d → Mat d), IsUniformlyElliptic (cube x l) a →
        IsSkewW2Infty (cube x l) K →
        IsUniformlyElliptic (cube x l) (fun y ↦ a y + (K y - volumeAverageMat (cube x l) K)) →
        let E := homogErrorS s 1 x l a σ
        let B := (skewSize σ l (cube x l) K).toReal
        homogErrorS s 1 x l (fun y ↦ a y + (K y - volumeAverageMat (cube x l) K)) σ ≤
          C * s⁻¹ * (1 + E + B) ^ 2 * (E + B) := by
  obtain ⟨C, hC, hmain⟩ := familyError_add_smooth_skew_le hd (Real.sqrt d)
  refine ⟨C, hC, fun x l s σ hs hs' hσ a K ha hK hb ↦ ?_⟩
  intro E B
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  obtain ⟨hdom, -, hfin, hvol⟩ := compare_cube_domain x l
  have hdiam : ∀ y ∈ cube x l, ∀ z ∈ cube x l,
      Homogenization.Book.Ch02.vecNorm (y - z) ≤ Real.sqrt d * (3 : ℝ) ^ l := by
    intro y hy z hz
    rw [mem_cube_iff_norm_sub_lt] at hy hz
    refine (Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm _).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    linarith only [norm_sub_le_norm_sub_add_norm_sub y x z, norm_sub_rev x z, hy, hz]
  have h := hmain (l := l) (s := s) (σ := σ) hs hs' hσ (U := cube x l)
    hdom.isOpen hdom.isBoundedDomain.isBounded hdom.convex hdiam
    (G := cube x l) hdom.isOpen.measurableSet
    (hvol ▸ pow_pos (zpow_pos three_pos _) _) subset_rfl
    (FirstOrder.foFamily_isWeighted hs x l) (FirstOrder.foFamily_isSubdivisionClosed x l)
    (fun k hk ↦ ite_eq_right (show ¬k ≤ l by omega))
    (fun k hne ↦ by
      by_cases hk : k ≤ l
      · exact ite_eq_left hk
      · rw [subcubeFamily, ite_eq_right hk] at hne
        exact absurd hne Set.not_nonempty_empty)
    (fun k Q hQ ↦ by
      unfold subcubeFamily at hQ
      split_ifs at hQ with hk
      · obtain ⟨z, hz, rfl⟩ := hQ
        exact (perturb_subcube_subset _ x hk hz).trans (compare_rotCube_one x l).subset
      · exact hQ.elim)
    ha hK
  have hEa : E = familyError (subcubeFamily 1 x l) (scaleWeight s l) a σ :=
    homogErrorS_eq_familyError hR (by rwa [compare_rotCube_one]) hs hσ
  rw [homogErrorS_eq_familyError hR (by rwa [compare_rotCube_one]) hs hσ, hEa]
  exact h.2

end AnomalousScaling.LocalStability
