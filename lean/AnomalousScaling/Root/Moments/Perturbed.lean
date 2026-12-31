module

public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Root.Moments.CentredFamily
import AnomalousScaling.Root.Near.Family
import AnomalousScaling.Prelim.Perturb.SmoothFamily
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Frozen.rotCube_isDomain

/-! # The centred perturbation estimate on one cube -/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_sq_eq_vecNormSq)
open scoped ENNReal

namespace AnomalousScaling.Root

variable {d : ℕ}

private theorem rootCentred_family_eq {R : Mat d} (i : ℤ)
    (V : Window d) (hV : V.rot.val = R ∧ V.centre = 0 ∧ V.scale = i) :
    V.cubeFamily .cor = subcubeFamily R 0 i := by
  funext k
  ext P
  simp only [Window.cubeFamily, Window.family, Set.mem_image, Set.mem_ofPred_eq,
    hV.1, hV.2.1, hV.2.2, subcubeFamily]
  by_cases hk : k ≤ i
  · rw [ite_eq_left hk]
    constructor
    · rintro ⟨x, ⟨_, z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨hk, z, hz, rfl⟩, rfl⟩
  · rw [ite_eq_right hk]
    simp [hk]

/-- Lemma 5.4(b.1) on the family of subcubes of one centred rotated cube, with the
subtracting average on that cube. -/
theorem rootMoment_perturb_centred [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : Mat d}, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (i : ℤ) {a : CoeffField d} {K : Vec d → Mat d} {s σ : ℝ},
        0 < s → s ≤ 1 / 32 → 0 < σ →
        let Q := rotCube R 0 i
        let b : CoeffField d := fun y ↦ a y + (K y - volumeAverageMat Q K)
        IsUniformlyElliptic Q a → IsUniformlyElliptic Q b → IsSkewW2Infty Q K →
        let E := homogErrorS s R 0 i a σ
        let B := (skewSize σ i Q K).toReal
        homogErrorS s R 0 i b σ ≤ C * s⁻¹ * (1 + E + B) ^ 2 * (E + B) := by
  obtain ⟨C, hC, hpert⟩ := familyError_add_smooth_skew_le hd (d : ℝ)
  refine ⟨C, hC, ?_⟩
  intro R hR i a K s σ hs hs' hσ Q b ha hb hK E B
  let V : Window d := ⟨⟨R, hR⟩, 0, i, 0, by ext j; simp⟩
  have hQ := isOpenBoundedConvexDomain_rotCube hR (0 : Vec d) i
  have hQ' := rotCube_isDomain hR (0 : Vec d) i
  have hA := V.isWeightedFamily .cor hs hs'
  have hAf : V.cubeFamily .cor = subcubeFamily R 0 i :=
    rootCentred_family_eq i V ⟨rfl, rfl, rfl⟩
  have hAw : V.errorWeight .cor s = scaleWeight s i := rfl
  rw [hAf, hAw] at hA
  have hTop k (hk : k > i + 2) : subcubeFamily R 0 i k = ∅ :=
    ite_eq_right (not_le.mpr (by omega))
  have hW k (hk : (subcubeFamily R 0 i k).Nonempty) :
      scaleWeight s i k = (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * ((i - k : ℤ) : ℝ)) := by
    by_cases h : k ≤ i
    · exact ite_eq_left h
    · rw [subcubeFamily, ite_eq_right h] at hk
      exact (Set.not_nonempty_empty hk).elim
  have hSub : ∀ k, ∀ P ∈ subcubeFamily R 0 i k, P ⊆ Q := by
    intro k P hP
    by_cases hk : k ≤ i
    · rw [subcubeFamily, ite_eq_left hk] at hP
      obtain ⟨z, hz, rfl⟩ := hP
      exact perturb_subcube_subset R 0 hk hz
    · simp only [subcubeFamily, ite_eq_right hk, Set.mem_empty_iff_false] at hP
  have hvol : 0 < (volume Q).toReal := by
    change 0 < (volume (rotCube R 0 i)).toReal
    rw [volume_toReal_rotCube hR]
    positivity
  have hdiam (y) (hy : y ∈ Q) (z) (hz : z ∈ Q) :
      vecNorm (y - z) ≤ (d : ℝ) * (3 : ℝ) ^ i := by
    have he := perturb_rotCube_dist_le hR hy hz
    rw [dist_eq_norm] at he
    apply le_of_sq_le_sq _ (by positivity)
    rw [vecNorm_sq_eq_vecNormSq, mul_pow]
    calc
      vecNormSq (y - z) = ∑ j : Fin d, |(y - z) j| ^ 2 := by
        change ∑ j : Fin d, (y - z) j * (y - z) j = _
        exact Finset.sum_congr rfl fun j _ ↦ by rw [sq_abs, pow_two]
      _ ≤ ∑ _j : Fin d, (Real.sqrt d * (3 : ℝ) ^ i) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _)
          ((norm_le_pi_norm (y - z) j).trans he) _
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
  have h := (hpert hs hs' hσ hQ.isOpen hQ'.2.1 hQ.convex
    hdiam hQ.isOpen.measurableSet hvol
    (Set.Subset.rfl : Q ⊆ Q) hA (rootCentred_subdivision hR i) hTop hW hSub ha hK).2
  rw [homogErrorS_eq_familyError hR hb hs hσ]
  rw [← homogErrorS_eq_familyError hR ha hs hσ] at h
  exact h

end AnomalousScaling.Root
