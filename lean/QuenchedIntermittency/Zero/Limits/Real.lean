module

public import QuenchedIntermittency.Zero.Limits.Interp
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
import QuenchedIntermittency.Common.Rates.PowerMean
import Mathlib.Analysis.Convex.Continuous
import AnomalousScaling.Prelim.Pullback.Measurable

/-!
# Step 2 at real orders (`06-zero.tex:24`)

`qizero_liminf_spatial_real`: the lower bound `ξ_r` for the lower logarithmic rate of the inviscid spatial average at the
rational orders `r ∈ [2, p_♭]` passes to all real `p ∈ [2, p_♭]`, for `ξ` convex on `[2, p_*]` with `p_♭ < p_*`
(*The intermittent field*, Theorem 3.4(b)): `qizero_liminf_real` with the monotonicity of power means.
-/

public section

open Filter Topology Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace QuenchedIntermittency.Zero

variable {d : ℕ}

theorem qizero_liminf_spatial_real [NeZero d] {pf pstar : ℝ} (hpf : pf < pstar) {ξf : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc 2 pstar) ξf) {ω : ℤ → ShellField d} {ξ : Vec d}
    (hQ : ∀ r : ℚ, 2 ≤ (r : ℝ) → (r : ℝ) ≤ pf → (ξf r : EReal) ≤
      liminf (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal
        (inviscidSpatialAvg (r : ℝ) 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
        ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop)
    {p : ℝ} (h2 : 2 ≤ p) (hp : p ≤ pf) :
    (ξf p : EReal) ≤ liminf (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal
        (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
        ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop := by
  refine qizero_liminf_real (x := fun r k ↦ ENNReal.ofReal
    (inviscidSpatialAvg r 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) hQ ?_ ?_ h2 hp
  · intro r p hr hrp k
    have hnn : ∀ s : ℝ, 0 ≤ inviscidSpatialAvg s 0 (-((k : ℤ) + 2)) (by omega) ξ ω := fun s ↦
      div_nonneg (finsum_nonneg fun y ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (Nat.cast_nonneg _)
    rw [ENNReal.ofReal_rpow_of_nonneg (hnn r) (div_pos (hr.trans_le hrp) hr).le]
    exact ENNReal.ofReal_le_ofReal (Common.qicommon_cellAvg_rpow_le _ _ (fun y ↦ vecNorm_nonneg _) hr hrp)
  · intro p hlt hple
    have hI : Set.Ioo 2 pstar ⊆ Set.Icc 2 pstar := Set.Ioo_subset_Icc_self
    have hc := (hconv.subset hI (convex_Ioo 2 pstar)).continuousOn isOpen_Ioo
    have hξc : ContinuousAt ξf p :=
      hc.continuousAt (Ioo_mem_nhds hlt (hple.trans_lt hpf))
    exact (continuousAt_const.div continuousAt_id (ne_of_gt (show 0 < p by linarith))).mul hξc

end QuenchedIntermittency.Zero
