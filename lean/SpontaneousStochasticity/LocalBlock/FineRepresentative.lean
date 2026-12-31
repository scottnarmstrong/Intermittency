module

public import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.Holderlocal.ClosedRepresentative

/-! # Closed representatives with the original weak gradient -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Pairing
open scoped ENNReal

/-- Extending the fine Hölder representative to the closure preserves
the pair norm on the open window. Keeping the original gradient makes
it usable in the signed pairing and its weak equation. -/
theorem localBlock_fineRepresentative {d : ℕ} {V : Set (Vec d)} (hV : MeasurableSet V) (w : H1Function V)
    (v : Vec d → ℝ) (hv : v =ᵐ[volume.restrict V] w.toFun)
    (m : ℤ) (β σ : ℝ) (hβ : β < 1) (F : Vec d → Vec d)
    (hN : holderPairNorm m β σ V v F < ⊤) :
    ∃ r : H1Function V, r.grad = w.grad ∧ ContinuousOn r.toFun (closure V) ∧
      holderPairNorm m β σ V r.toFun F = holderPairNorm m β σ V v F := by
  let L := pairingHolderSeminormOn V (1 - β) v
  let K := L.toReal
  let a := ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ)))
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hL : L < ⊤ := by
    have hh : a * L < ⊤ := (le_add_right le_rfl).trans_lt hN
    by_contra! h
    rw [top_unique h, ENNReal.mul_top ha] at hh
    exact lt_irrefl _ hh
  have hpoint (x : Vec d) (hx : x ∈ V) (y : Vec d) (hy : y ∈ V) :
      |v x - v y| ≤ K * euclideanDist x y ^ (1 - β) := by
    by_cases hxy : x = y
    · subst y
      rw [sub_self, abs_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
    · have hpos : 0 < euclideanDist x y ^ (1 - β) := by
        apply Real.rpow_pos_of_pos
        rw [euclideanDist_eq_norm_sub_ofVec]
        apply norm_pos_iff.mpr
        intro h
        exact hxy ((HilbertVec.continuousLinearEquivVec d).symm.injective (sub_eq_zero.mp h))
      apply (div_le_iff₀ hpos).1
      have hh : ENNReal.ofReal (|v x - v y| / euclideanDist x y ^ (1 - β)) ≤ L := by
        rw [← Real.norm_eq_abs]
        exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy
          (le_iSup (fun _ : x ≠ y => _) hxy))))
      exact (ENNReal.ofReal_le_iff_le_toReal hL.ne).1 hh
  obtain ⟨r, hr, hCr, _⟩ :=
    Holderlocal.exists_closed_holderlocal_representative (sub_pos.mpr hβ) ENNReal.toReal_nonneg hpoint
  have he : r =ᵐ[volume.restrict V] w.toFun := by
    refine Filter.EventuallyEq.trans ?_ hv
    exact ae_restrict_of_forall_mem hV (fun x hx => hr hx)
  have hweak : HasWeakGradientOn V r w.grad := by
    intro i φ hφ hc hφV
    refine (integral_congr_ae (he.mono fun x hx => ?_)).trans
      (w.hasWeakGradient i φ hφ hc hφV)
    rw [hx]
  let rH : H1Function V := ⟨r, w.grad, w.memL2.ae_eq he.symm, w.gradMemL2, hweak⟩
  refine ⟨rH, rfl, hCr, ?_⟩
  have hEq : pairingHolderSeminormOn V (1 - β) r = pairingHolderSeminormOn V (1 - β) v := by
    unfold pairingHolderSeminormOn
    apply iSup_congr
    intro x
    apply iSup_congr
    intro hx
    apply iSup_congr
    intro y
    apply iSup_congr
    intro hy
    simp_rw [hr hx, hr hy]
  change holderPairNorm m β σ V r F = _
  unfold holderPairNorm
  rw [hEq]

end SpontaneousStochasticity.LocalBlock
