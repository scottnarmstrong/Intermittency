module

public import AnomalousScaling.Weighted.Leaf.Normalize
public import AnomalousScaling.Weighted.Leaf.Fields
import AnomalousScaling.Weighted.Recursion.Average

/-!
# Tiling the robust moment

The bound on every normalized affine solution passes to the robust
supremum in AZ 08:686–688.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

/-- A common bound on the children for every normalized perturbed
solution also bounds the robust affine supremum. -/
theorem leaf_robust_root_le_children {d : ℕ} [NeZero d] {ν γ θ Csl Cδ : ℝ} (hν : 0 < ν)
    (σ : ℤ → ℝ) {h : ℕ} {w : Window d} {n : ℤ} (hn : n + 2 ≤ w.scale - h)
    (e' : Vec d) {p : ℝ} (hp : 1 ≤ p) (ω : ℤ → ShellField d)
    (Y : (Fin d → ℤ) → ℝ≥0∞)
    (hchild : ∀ j ∈ cellIndex d 0 h, ∀ K ∈ w.perturbations γ (2 * θ),
      ∀ u : H1Function w.carrier,
      IsAdmissiblePair w (fun x ↦ coeffField ν w.scale ω x + K x) u (fun _ ↦ 0) →
      normalizedSize σ Cδ w.scale w.carrier u.toFun (fun _ ↦ 0) ≤ 1 →
      let v := childWindow h w j
      ENNReal.ofReal (windowCellMoment n e' p v u.grad) ^ (1 / p) ≤
        ENNReal.ofReal Csl * affineObservable n e' p v (coeffField ν v.scale ω) ^ (1 / p) +
          Y j * maximalObservable σ Cδ n e' p v (coeffField ν v.scale ω) ^ (1 / p))
    :
    let s := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    let v := childWindow h w
    robustObservable ν γ θ n e' p w ω ^ (1 / p) ≤
      ENNReal.ofReal (chiConstant d * Csl) *
        ((∑ j ∈ s, affineObservable n e' p (v j) (coeffField ν (v j).scale ω)) /
          (s.card : ℝ≥0∞)) ^ (1 / p) +
      ((∑ j ∈ s, (ENNReal.ofReal (chiConstant d) * Y j) ^ p *
        maximalObservable σ Cδ n e' p (v j) (coeffField ν (v j).scale ω)) /
          (s.card : ℝ≥0∞)) ^ (1 / p) := by
  intro s v
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpi : p * (1 / p) = 1 := by rw [mul_comm, one_div_mul_cancel hp0.ne']
  have hi : 0 < 1 / p := one_div_pos.2 hp0
  have hχ : 0 ≤ chiConstant d := by unfold chiConstant; positivity
  apply (ENNReal.rpow_le_rpow_iff hp0).1
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  refine iSup₂_le fun K hK ↦ ?_
  obtain ⟨ha, _⟩ := leaf_elliptic_perturbation hν w ω hK
  rw [affineObservable_eq n e' p ha]
  refine iSup₂_le fun ξ hξ ↦ ?_
  apply (ENNReal.rpow_le_rpow_iff hi).1
  rw [← ENNReal.rpow_mul, hpi, ENNReal.rpow_one]
  obtain ⟨u, hu, hN, hgrad⟩ := exists_leaf_normalized_solution σ Cδ w ha ξ hξ
  have hn' : n + 2 ≤ w.scale := hn.trans (sub_le_self _ (Int.natCast_nonneg h))
  rw [← windowCellMoment_congr_ae hn' e' p hgrad, windowCellMoment_smul n e' hχ hn',
    ENNReal.ofReal_mul (Real.rpow_nonneg hχ _), ENNReal.mul_rpow_of_nonneg _ _ hi.le,
    ← ENNReal.ofReal_rpow_of_nonneg hχ hp0.le, ← ENNReal.rpow_mul, hpi, ENNReal.rpow_one]
  let A := fun j ↦ affineObservable n e' p (v j) (coeffField ν (v j).scale ω)
  let B := fun j ↦ maximalObservable σ Cδ n e' p (v j) (coeffField ν (v j).scale ω)
  have H := windowCellMoment_root_le_child_averages hn e' hp u.grad (ENNReal.ofReal Csl)
    A B Y (fun j hj ↦ hchild j hj K hK u hu hN)
  refine (mul_le_mul_right H _).trans_eq ?_
  simp only [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hχ]
  congr 1
  change _ = ((∑ j ∈ s, (ENNReal.ofReal (chiConstant d) * Y j) ^ p * B j) /
     (s.card : ℝ≥0∞)) ^ (1 / p)
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc]
  rw [← Finset.mul_sum, mul_div_assoc, ENNReal.mul_rpow_of_nonneg _ _ hi.le,
    ← ENNReal.rpow_mul, hpi, ENNReal.rpow_one]

end AnomalousScaling.Weighted
