module

public import LagrangianIntermittency.Ext.Floor.Layer.Tiles
import LagrangianIntermittency.Ext.Floor.Layer.Selection

/-! # Quantitative comparison along the star-connected layer

Step 4 of Lemma 9.3 of `sections/06-floor.tex` propagates a seed bound
across a simple star path. The factor per tile is the neighbour-comparison
constant. -/

public section

open MeasureTheory SimpleGraph Homogenization
open Algsuperdiff.Section5.Percolation

namespace LagrangianIntermittency.FloorLayer

/-- After the seed comparison, each star edge costs one more factor of `cnb`.
The site count bounds the total number of comparisons, including the seed. -/
theorem floorLayer_chain {d : ℕ} (x : Vec d) (j : ℤ)
    {B : Set (Fin d → ℤ)} (hB : B.Finite) (hconn : ((floorStar d).induce B).Preconnected)
    (w₀ : B) {u : Vec d → ℝ} {cnb t : ℝ} (hc : 0 < cnb) (hc₁ : cnb ≤ 1) (ht : 0 < t)
    (hseed : ∀ᵐ y ∂volume.restrict (floorTile x j w₀.1), cnb * t ≤ u y)
    (hstep : ∀ a b : B, (floorStar d).Adj a.1 b.1 → ∀ s : ℝ, 0 < s →
      (∀ᵐ y ∂volume.restrict (floorTile x j a.1), s ≤ u y) →
        ∀ᵐ y ∂volume.restrict (floorTile x j b.1), cnb * s ≤ u y) :
    ∀ w : B, ∀ᵐ y ∂volume.restrict (floorTile x j w.1), cnb ^ B.ncard * t ≤ u y := by
  have hwalk (w : B) (p : ((floorStar d).induce B).Walk w₀ w) :
      ∀ᵐ y ∂volume.restrict (floorTile x j w.1), cnb ^ (p.length + 1) * t ≤ u y := by
    induction p using Walk.concatRec with
    | Hnil => simpa only [Walk.length_nil, zero_add, pow_one] using hseed
    | Hconcat p h ih =>
      have hnext := hstep _ _ h _ (mul_pos (pow_pos hc _) ht) (ih hseed)
      simpa only [Walk.length_concat, pow_succ', mul_assoc] using hnext
  intro w
  obtain ⟨p, -, hp⟩ := floorStar_short_path hB hconn w₀ w
  exact (hwalk w p).mono fun y hy ↦
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hc.le hc₁ (Nat.succ_le_of_lt hp)) ht.le).trans hy

end LagrangianIntermittency.FloorLayer
