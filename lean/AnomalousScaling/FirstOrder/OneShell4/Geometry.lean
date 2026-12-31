module

public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.Frozen.Defs.pairIndex
import AnomalousScaling.FirstOrder.OneShellA.Family

/-!
# The child cover used for the band forcing

The cubes in the definition of the forcing norm have bounded-volume
enlargements on which both the parent solution and the child solution have
good-event estimates (AZ 13:392–396).
-/

public section

open Homogenization

namespace AnomalousScaling.FirstOrder

/-- The enlargement in AZ 13:394 is either two-inner in the child or
the child itself. In both cases it is four-inner in the parent and is
at most five scales larger than the original cube. -/
theorem oneShell_band_cover {d : ℕ} {n L' L m k t : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hm : L + 2 ≤ m)
    (i : pairIndex d n L' L m) (hk : L' < k) {q : Vec d × ℤ}
    (ht : L' ≤ t) (htL : t ≤ L - 6)
    (hq : q ∈ foCubes (latticePt n i.1.1) L k (latticePt n i.1.2) t) :
    ∃ (y : Vec d) (l : ℤ), cube q.1 q.2 ⊆ cube y l ∧ l ≤ q.2 + 5 ∧
      IsFoInner 4 L' (latticePt n (0 : Fin d → ℤ)) m y l ∧
      ((y = latticePt n i.1.1 ∧ l = L) ∨ IsFoInner 2 L' (latticePt n i.1.1) L y l) := by
  obtain ⟨hlat, hlat', hz, hz'⟩ := osa_geometry hs i
  have hc : ∃ w : Fin d → ℤ, latticePt n i.1.1 = latticePt (L' - 2) w := hlat 1
  have hU : IsFoInner 1 L' (latticePt n i.1.1) L (latticePt n i.1.2) t :=
    isFoInner_of (by decide) ht (by omega) hlat' (by
      rw [Nat.cast_one, one_mul]
      exact hz'.trans (half_le_self (zpow_nonneg zero_le_three _)))
  have hpower : (3 : ℝ) ^ (L - 2) ≤ 3 ^ (m - 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  rcases foCubes_subset_inner (by decide) hc hU hk hq with ⟨y, l, hy, hl, hsub⟩ | ⟨hl, -⟩
  · have hy' : ‖y - latticePt n i.1.1‖ ≤ 2 * (3 : ℝ) ^ (L - 2) := by
      exact_mod_cast hy.2.2
    have hh := norm_sub_le_norm_sub_add_norm_sub y (latticePt n i.1.1) (latticePt n (0 : Fin d → ℤ))
    refine ⟨y, l, hsub, by omega, isFoInner_of le_rfl hy.1.1 (by have := hy.2.1; omega)
      hy.1.2.2.1 ?_, Or.inr hy⟩
    push_cast
    linarith only [hh, hy', hz, hpower, zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (m - 2)]
  · refine ⟨latticePt n i.1.1, L, foCubes_subset hq, by omega,
      isFoInner_of le_rfl hs.2.1 (by omega) hc ?_, Or.inl ⟨rfl, rfl⟩⟩
    push_cast
    linarith only [hz, zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (m - 2)]

end AnomalousScaling.FirstOrder
