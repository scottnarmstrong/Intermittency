module

public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Model.Core.Model
import AnomalousScaling.Prelim.Perturb.SmoothSmall
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Root.Near.Cutoff

/-! # The centered larger-shell comparison of AZ §5.4 -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.Readout

/-- AZ Lemma 5.3(b.2) with Young parameter one and the larger-shell increment
centered on the testing cube (*The multifractal structure*, §9, line 78). -/
theorem centeredCutoff_error_sq_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {R : Mat d}, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (j L : ℤ) (ω : ℤ → ShellField d) {ν σ s : ℝ},
      0 < ν → 0 < σ → 0 < s → s ≤ 1 / 4 →
      let T := rotCube R x j
      let K : CoeffField d := fun y ↦ coeffField ν L ω y - coeffField ν j ω y
      let B := (skewSize σ j T K).toReal
      homogErrorS s R x j (coeffField ν j ω).toFun σ ≤ 1 →
      B ≤ C⁻¹ →
      homogErrorS s R x j (fun y ↦ coeffField ν L ω y - volumeAverageMat T K) σ ^ 2 ≤
        3 * homogErrorS s R x j (coeffField ν j ω).toFun σ ^ 2 + C * B ^ 2 := by
  obtain ⟨C, hC, hpert⟩ := homogErrorS_add_smooth_skew_sq_le (d := d) hd
  refine ⟨C, hC, ?_⟩
  intro R hR x j L ω ν σ s hν hσ hs hs' T K B hE hB
  have hT := rotCube_isDomain hR x j
  have hTc := isOpenBoundedConvexDomain_rotCube hR x j
  have hvol : 0 < (volume T).toReal :=
    ENNReal.toReal_pos (hT.1.measure_ne_zero volume hT.2.2) hT.2.1.measure_lt_top.ne
  have ha := coeffField_isUniformlyElliptic hν j ω hT.2.1
  have hK := Root.rootNear_isSkewW2Infty ν L j ω hTc.2.2 hT.2.1
  have h := hpert hR hT.1.measurableSet hvol (Set.Subset.rfl : T ⊆ T)
    ha hK hσ hs hs' (δ := 1) zero_lt_one le_rfl hE hB
  have heq : (fun y ↦ coeffField ν j ω y + (K y - volumeAverageMat T K)) =
      (fun y ↦ coeffField ν L ω y - volumeAverageMat T K) := by
    funext y
    dsimp only [K]
    abel
  rw [heq, inv_one, mul_one] at h
  rw [← one_div] at hB
  have hCB := (le_div_iff₀ (zero_lt_one.trans_le hC)).1 hB
  have hfactor : 1 + 1 + C * B ≤ 3 := by
    rw [mul_comm C B]
    linarith only [hCB]
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)) le_rfl)

end AnomalousScaling.Readout
