module

public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.structureFunction
public import IntermittentField.Block.Decoupling.Apply

/-! # The hypotheses of AZ's Theorem 3.18 for the pieces `Φ_{k,α}`

`03:92–98`: the pieces are measurable for the past of the coarse cube and satisfy the growth and
Lipschitz bounds of AZ's Theorem 3.18 at `p = 2`, with the weight `v_{k,α}` as majorant.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d r : ℕ} {M : ABKModel d} {m L L' : ℤ} {D : Design d r}
  {hs : ∀ k, D.slot k + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m} {ha : D.ambient + 2 ≤ L'} {b : ℝ}
  {S : Fin r → Fin d → ℝ} {E : ℝ} {Ω' : Type}
  {Θ : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
      ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → Ω' →
      (Fin r → Mat d) × Mat d → Fin r → Mat d}

/-- The piece `Φ_{k,α}` at a pair of the slot's scale is measurable (hypothesis of AZ). -/
theorem dc_phi_measurable [NeZero d] [mΩ : MeasurableSpace Ω']
    (hΘ : ∀ i x Tq, Measurable fun q : Ω' × ((Fin r → Mat d) × Mat d) ↦ Θ i x Tq q.1 q.2)
    (k : Fin r) (α : Fin d) (ι : pairIndex d (D.slot k) L' L m) (A : Mat d) :
    Measurable[(sigmaLE M L' (cube (latticePt (D.slot k) ι.1.2) L')).prod mΩ]
      fun z ↦ dcPhiAt M D hs ha b S E Θ k α
        ((dcPairEquiv (D.slot_le k) ha (hs k).2.1).symm ι) z A := by
  obtain ⟨i, rfl⟩ := (dcPairEquiv (D.slot_le k) ha (hs k).2.1).surjective ι
  have hc : latticePt (D.slot k) ((dcPairEquiv (D.slot_le k) ha (hs k).2.1 i).1.2) =
      latticePt D.ambient i.1.2 := latticePt_dcScale (D.slot_le k) _
  rw [hc, Equiv.symm_apply_apply]
  exact measurable_dcPhiAt hs hΘ k α i A

/-- Growth and Lipschitz bounds of the piece at `p = 2` (hypotheses of AZ). -/
theorem dc_phi_bounds [Nonempty (Fin r)] [Nonempty (Fin d)] [NeZero d] {K : ℝ}
    (hK : D.HasMarginalConstant K) (hb : 3 / 4 ≤ b) (hS : ∀ k α, 1 / 8 ≤ S k α) {AΘ LΘ : ℝ}
    (hA0 : 0 ≤ AΘ) (hL0 : 0 ≤ LΘ)
    (hA : ∀ i x Tq ω' p, √(∑ j, matInner (Θ i x Tq ω' p j) (Θ i x Tq ω' p j)) ≤ AΘ)
    (hL : ∀ i x Tq ω' U A A', √(∑ j, matInner (Θ i x Tq ω' (U, A) j - Θ i x Tq ω' (U, A') j)
        (Θ i x Tq ω' (U, A) j - Θ i x Tq ω' (U, A') j)) ≤
      LΘ * √(∑ j, matInner (U j) (U j)) * matrixOperatorNorm (A - A'))
    (hEA : 6 * K * AΘ ≤ E) (hEL : 6 * K * LΘ ≤ E) (hE : 0 < E) (k : Fin r) (α : Fin d)
    (hSe : S k α = (structureFunction M (D.slot k) (Pi.single α 1) (Pi.single α 1) 2 L').toReal)
    (ι : pairIndex d (D.slot k) L' L m) (z : (ℤ → ShellField d) × Ω') (A A' : Mat d) :
    matrixOperatorNorm (dcPhiAt M D hs ha b S E Θ k α
        ((dcPairEquiv (D.slot_le k) ha (hs k).2.1).symm ι) z A) ≤
        Real.exp ((2 - 1) * matrixOperatorNorm (A - 1)) *
          ((structureFunction M (D.slot k) (Pi.single α 1) (Pi.single α 1) 2 L').toReal +
            cellAvg (pairCells d (D.slot k) L' ι.1) fun y ↦
              vecNorm (obsGrand M (hs k) (Pi.single α 1) y z.1) ^ (2 : ℝ)) ∧
      matrixOperatorNorm (dcPhiAt M D hs ha b S E Θ k α
          ((dcPairEquiv (D.slot_le k) ha (hs k).2.1).symm ι) z A -
        dcPhiAt M D hs ha b S E Θ k α ((dcPairEquiv (D.slot_le k) ha (hs k).2.1).symm ι) z A') ≤
        2 * Real.exp ((2 - 2) * (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
          matrixOperatorNorm (A - A') *
          ((structureFunction M (D.slot k) (Pi.single α 1) (Pi.single α 1) 2 L').toReal +
            cellAvg (pairCells d (D.slot k) L' ι.1) fun y ↦
              vecNorm (obsGrand M (hs k) (Pi.single α 1) y z.1) ^ (2 : ℝ)) := by
  obtain ⟨i, rfl⟩ := (dcPairEquiv (D.slot_le k) ha (hs k).2.1).surjective ι
  obtain ⟨h1, h2⟩ := dcPhiAt_bounds (M := M) (hs := hs) (ha := ha) hK hb hS hA0 hL0 hA hL hEA hEL hE k α i z
  rw [Equiv.symm_apply_apply]
  have hv : dcV D i.1 (dcG M D hs ha i z.1) S k α =
      (structureFunction M (D.slot k) (Pi.single α 1) (Pi.single α 1) 2 L').toReal +
        cellAvg (pairCells d (D.slot k) L' (dcPairEquiv (D.slot_le k) ha (hs k).2.1 i).1)
          fun y ↦ vecNorm (obsGrand M (hs k) (Pi.single α 1) y z.1) ^ (2 : ℝ) := by
    rw [← hSe]
    simp only [dcV, dcG, obsGrand, Real.rpow_two]
    rfl
  have hv0 : 0 ≤ dcV D i.1 (dcG M D hs ha i z.1) S k α := (dcV_pos D _ _ hS k α).le
  rw [← hv]
  refine ⟨(h1 A).trans (le_mul_of_one_le_left hv0 (Real.one_le_exp
    (mul_nonneg (by norm_num) (matrixOperatorNorm_nonneg _)))), ?_⟩
  have hn := matrixOperatorNorm_nonneg (A - A')
  simp only [sub_self, zero_mul, Real.exp_zero, mul_one]
  nlinarith [h2 A A', mul_nonneg hv0 hn]

end IntermittentField
