module

public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Shared.Subdivision

/-!
# The triadic subcubes of a cube as a weighted family

The family `A_k = 𝒬_k(Q)`, `Q = x + □_l`, with the weights of `ℰ_s`, is a weighted family closed
under subdivision (`sections/05-preliminaries.tex:129-133`), as required by Lemma
`l.pre.perturb`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- The weights of `ℰ_s` have total mass one. -/
theorem foScaleWeight_hasSum {s : ℝ} (hs : 0 < s) (l : ℤ) : HasSum (scaleWeight s l) 1 := by
  have hr1 : (3 : ℝ) ^ (-(2 * s)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hs])
  have hinj : Function.Injective fun n : ℕ ↦ l - (n : ℤ) := fun m n h ↦ by
    simp only at h
    lia
  refine (hinj.hasSum_iff fun k hk ↦ ?_).1 ?_
  · refine ite_eq_right fun hkl ↦ hk ⟨(l - k).toNat, ?_⟩
    simp only [Int.toNat_of_nonneg (sub_nonneg.2 hkl)]
    lia
  have h := (hasSum_geometric_of_lt_one (Real.rpow_nonneg zero_le_three _) hr1).mul_left
    (1 - (3 : ℝ) ^ (-(2 * s)))
  rw [mul_inv_cancel₀ (sub_pos.2 hr1).ne'] at h
  refine h.congr_fun fun n ↦ ?_
  have hn : l - (n : ℤ) ≤ l := by lia
  simp only [Function.comp, scaleWeight, ite_eq_left hn, sub_sub_cancel, Int.cast_natCast,
    Real.rpow_mul_natCast zero_le_three]

/-- The cubes `𝒬_k(Q)`, `k ≤ l`, of `Q = x + □_l` form a weighted family with the weights of
`ℰ_s`. -/
theorem foFamily_isWeighted {s : ℝ} (hs : 0 < s) (x : Vec d) (l : ℤ) :
    IsWeightedFamily (subcubeFamily (1 : Mat d) x l) (scaleWeight s l) := by
  refine ⟨⟨l, fun k hk ↦ ⟨ite_eq_right (not_le.2 hk), ite_eq_right (not_le.2 hk)⟩⟩,
    fun k ↦ ?_, fun k Q hQ ↦ ?_, fun k ↦ ?_, (foScaleWeight_hasSum hs l).summable⟩
  · unfold subcubeFamily
    split_ifs
    · refine ((finite_cellIndex d k l).image fun z ↦
        rotCube (1 : Mat d) (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k).subset ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    · exact Set.finite_empty
  · unfold subcubeFamily at hQ
    split_ifs at hQ
    exacts [let ⟨_, _, h⟩ := hQ; ⟨1, one_mem _, _, h⟩, absurd hQ (Set.notMem_empty _)]
  · unfold scaleWeight
    split_ifs
    · exact mul_nonneg (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (by linarith only [hs]))) (Real.rpow_nonneg zero_le_three _)
    · exact le_rfl

/-- The triadic subcubes of `Q = x + □_l` are closed under subdivision. -/
theorem foFamily_isSubdivisionClosed [NeZero d] (x : Vec d) (l : ℤ) :
    IsSubdivisionClosed (subcubeFamily (1 : Mat d) x l) :=
  Weighted.isSubdivisionClosed_subcubeFamily (one_mem _) x l

end AnomalousScaling.FirstOrder
