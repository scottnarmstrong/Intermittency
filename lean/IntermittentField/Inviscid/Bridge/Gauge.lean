module

public import IntermittentField.Inviscid.Bridge.Cutoff
public import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Gauge.Recentered

/-! The two stream conventions differ by the positive anchored shells, as in §7.1. -/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Filter Homogenization SpontaneousStochasticity
open scoped Matrix.Norms.Elementwise Topology

namespace IntermittentField

/-- The SS stream is the AZ cutoff at level zero plus the positive anchored shells. -/
theorem ivbridge_anchoredStream_eq {d : ℕ} (M : ABKModel d)
    (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M) (x : Vec d) :
    anchoredStream hγ ⟨ω, hω⟩ x = coeffField 0 0 ω x + Viscous.anchoredStream_smooth ⟨ω, hω⟩ x := by
  let j : OmegaReg d M.gamma := ⟨ω, hω⟩
  have he : Viscous.anchoredStream_rough j x = coeffField 0 0 ω x := by
    obtain ⟨l, hl⟩ := Cutoff.exists_nat_openOriginCube_of_isCompact (isCompact_singleton (x := x))
    have hx := hl (Set.mem_singleton x)
    have hgood := Gauge.lowerTailGood_of_omegaReg hγ.1 j
    ext i k
    have habk := (Cutoff.lowerTailGood_tendstoUniformlyOn_finiteLowerCutoff_entry hgood
      (l : ℤ) 0 i k).tendsto_at hx
    have hc : Continuous fun A : Mat d ↦ A i k := (continuous_apply k).comp (continuous_apply i)
    have hss := (hc.tendsto _).comp
      ((Viscous.anchoredStream_rough_tendstoLocallyUniformly hγ j).tendstoLocallyUniformlyOn.tendsto_at
        (Set.mem_univ x))
    rw [ivbridge_cutoff_eq M hγ.1 hω, Cutoff.cutoff_apply_entry]
    apply tendsto_nhds_unique _ habk
    change Tendsto (fun n : ℕ ↦ (∑ r ∈ Finset.range n, j.1 (-(r : ℤ)) x) i k) atTop
      (𝓝 (Viscous.anchoredStream_rough j x i k)) at hss
    simpa only [Cutoff.finiteLowerCutoff_apply_entry_eq_sum_range_desc, Matrix.sum_apply,
      zero_sub] using hss
  rw [Viscous.anchoredStream_eq_rough_add_smooth, he]

/-- The difference between the SS anchored stream and the AZ cutoff at level zero is locally
Lipschitz. In fact each of its entries is continuously differentiable. -/
theorem ivbridge_anchoredStream_gauge {d : ℕ} (M : ABKModel d)
    (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M) (i k : Fin d) :
    ContDiff ℝ 1 fun x ↦ (anchoredStream hγ ⟨ω, hω⟩ x - coeffField 0 0 ω x) i k := by
  have he : (fun x ↦ (anchoredStream hγ ⟨ω, hω⟩ x - coeffField 0 0 ω x) i k) =
      fun x ↦ Viscous.anchoredStream_smooth ⟨ω, hω⟩ x i k := by
    funext x
    rw [ivbridge_anchoredStream_eq M hγ hω, add_sub_cancel_left]
  rw [he]
  exact Viscous.anchoredStream_smooth_contDiff_entry hγ ⟨ω, hω⟩ i k

end IntermittentField
