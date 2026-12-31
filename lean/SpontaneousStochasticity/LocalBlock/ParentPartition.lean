module

public import SpontaneousStochasticity.LocalBlock.AssignedCells
public import SpontaneousStochasticity.LocalBlock.PartitionIntegral
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Exact signed decomposition over the assigned parent groups -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Interfaces.Dirmean
open scoped ENNReal

/-- After inserting the child partition, regrouping by the half-open
parent assignment preserves the integral and its sign. The top-to-parent
volume ratio is exactly the reciprocal of the number of interior parents. -/
theorem localBlock_parentPartition {d : ℕ} (m k k1 h : ℤ)
    (M N : ℕ) (hk1 : 1 ≤ k1)
    (hM : 2 * (M : ℝ) + 1 = (3 : ℝ) ^ (k1 + 1))
    (hN : 2 * (N : ℝ) + 1 = (3 : ℝ) ^ (h - k - k1))
    (C : ℝ) (ψ : Vec d → ℝ) (hψ : isDirichletCellBump (m + k) C ψ)
    (f : Vec d → ℝ) :
    let b := (3 : ℝ) ^ (m + k - 1)
    let L := (3 : ℝ) ^ (m + h)
    let B := (3 : ℝ) ^ (m + k + k1)
    let y (l : Fin d → ℤ) : Vec d := b • fun i => (l i : ℝ)
    let Q := openCube (0 : Vec d) L
    let A := localBlock_assignedGroups d M N b L
    let I := localBlock_parentGrid d N
    IntegrableOn f Q → tsupport f ⊆ Q →
    I ⊆ A ∧
    volumeAverage Q f = (I.card : ℝ)⁻¹ *
      ∑ a ∈ A, (volume (openCube (0 : Vec d) B)).toReal⁻¹ *
        ∑ l ∈ localBlock_assignedChildren M b L a,
          ∫ x in openCube (y l) ((3 : ℝ) ^ (m + k)), ψ (x - y l) * f x := by
  classical
  intro b L B y Q A I hf hs
  have hb : 0 < b := by dsimp only [b]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have ha : (3 : ℝ) ^ (m + k) = 3 * b := by
    change _ = 3 * (3 : ℝ) ^ (m + k - 1)
    calc
      _ = (3 : ℝ) ^ (m + k - 1 + 1) := by congr 1; omega
      _ = _ := by rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm]
  have hBr : B = b * (2 * (M : ℝ) + 1) := by
    rw [hM]
    change (3 : ℝ) ^ (m + k + k1) = (3 : ℝ) ^ (m + k - 1) * _
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  have hLr : L = (2 * (N : ℝ) + 1) * B := by
    rw [hN]
    change (3 : ℝ) ^ (m + h) = _ * (3 : ℝ) ^ (m + k + k1)
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  have hab : 3 * b < B := by
    rw [← ha]
    exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
  constructor
  · intro l hl
    have hsub := (localBlock_parentCube_subset_iff hB (N := N) (a := l)).2 hl
    rw [← hLr] at hsub
    have hh := localBlock_assignedChildren_eq_of_subset hb l (by rw [← hBr]; exact hsub)
    change l ∈ (localBlock_parentGrid d (N + 1)).filter _
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · have hI : I ⊆ localBlock_parentGrid d (N + 1) := by
        intro a ha'
        simp only [I, localBlock_parentGrid, Finset.mem_Icc] at ha' ⊢
        constructor
        · intro i
          have hi : -(N : ℤ) ≤ a i := ha'.1 i
          change -((N + 1 : ℕ) : ℤ) ≤ a i
          omega
        · intro i
          have hi : a i ≤ (N : ℤ) := ha'.2 i
          change a i ≤ ((N + 1 : ℕ) : ℤ)
          omega
      exact hI hl
    · rw [hh]
      exact Finset.card_pos.mp (by rw [localBlock_card_childIndices]; positivity)
  obtain ⟨S, hS, hsum⟩ := localBlock_partitionIntegral (m + k) C ψ hψ (0 : Vec d) hL f hf
  let F (l : Fin d → ℤ) := ∫ x in openCube (y l) ((3 : ℝ) ^ (m + k)), ψ (x - y l) * f x
  have hfQ : Q.indicator f = f := by
    funext x
    by_cases hx : x ∈ Q
    · exact Set.indicator_of_mem hx f
    · rw [Set.indicator_of_notMem hx]
      by_contra hn
      exact hx (hs (subset_tsupport _ (Ne.symm hn)))
  rw [hfQ] at hsum
  have hg (l : Fin d → ℤ) (hl : l ∈ S) : localBlock_parentIndex M l ∈ A := by
    apply localBlock_parentIndex_mem_assignedGroups hb hB hab hBr hLr
    have he : ((3 : ℝ) ^ (m + k - 1) • fun i : Fin d => (l i : ℝ)) = fun i => b * (l i : ℝ) := by
      funext i
      rfl
    simpa only [ha, he] using (hS l).1 hl
  have hfilter (a : Fin d → ℤ) : S.filter (fun l => localBlock_parentIndex M l = a) =
      localBlock_assignedChildren M b L a := by
    ext l
    rw [Finset.mem_filter, localBlock_assignedChildren, Finset.mem_filter, hS, ha]
    constructor
    · rintro ⟨hl, he⟩
      exact ⟨he ▸ localBlock_mem_parentIndex M l, hl⟩
    · rintro ⟨hl, hm⟩
      exact ⟨hm, localBlock_parentIndex_eq_of_mem hl⟩
  have hsum' : (∫ x in Q, f x) = ∑ a ∈ A, ∑ l ∈ localBlock_assignedChildren M b L a, F l := by
    rw [hsum]
    change ∑ l ∈ S, F l = _
    rw [← Finset.sum_fiberwise_of_maps_to hg F]
    exact Finset.sum_congr rfl fun a _ => congrArg (fun U : Finset _ => ∑ l ∈ U, F l) (hfilter a)
  have hvol : (volume Q).toReal = (I.card : ℝ) * (volume (openCube (0 : Vec d) B)).toReal := by
    dsimp only [Q]
    rw [Classical.volume_openCube_side _ hL, Classical.volume_openCube_side _ hB,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), hLr, mul_pow]
    unfold I
    rw [localBlock_card_parentGrid]
    push_cast
    rfl
  change (volume Q).toReal⁻¹ * (∫ x in Q, f x) = _
  rw [hsum', hvol, mul_inv, mul_assoc]
  simp only [Finset.mul_sum, F]

end SpontaneousStochasticity.LocalBlock
