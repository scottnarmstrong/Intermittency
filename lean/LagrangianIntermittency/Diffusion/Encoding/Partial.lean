module

public import AnomalousScaling.Frozen.Defs.coeffField
public import LagrangianIntermittency.Frozen.Defs.truncateShells
import SpontaneousStochasticity.Gauge.Recentered
import IntermittentField.Inviscid.Bridge.Cutoff

/-! # Partial sums of the cutoff stream and of the truncated shells

For a sample `ω` with `LowerTailGood ω`, the partial sums `∑_{r<N} ω(m-r)(x)` converge to AZ's cutoff
`k_m(x)`; the shells of `ω^{(m)}` above `m` vanish, so the partial sums of the anchored stream of
`ω^{(m)}` are eventually those of the finitely many shells `1, …, m`. -/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling Filter Homogenization
open scoped Matrix.Norms.Elementwise Topology

namespace LagrangianIntermittency

variable {d : ℕ}

/-- The descending partial sums of a good sample converge to AZ's cutoff `k_m`. -/
theorem tendsto_range_sum_cutoff {ω : ℤ → ShellField d} (h : Cutoff.LowerTailGood ω) (m : ℤ)
    (x : Vec d) :
    Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range N, ω (m - (r : ℤ)) x) atTop
      (𝓝 (Cutoff.cutoff m ⟨ω, h⟩ x)) := by
  obtain ⟨l, hl⟩ := Cutoff.exists_nat_openOriginCube_of_isCompact (isCompact_singleton (x := x))
  have hx := hl (Set.mem_singleton x)
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun k ↦ ?_
  have := (Cutoff.lowerTailGood_tendstoUniformlyOn_finiteLowerCutoff_entry h (l : ℤ) m i k).tendsto_at
    hx
  simp only [Cutoff.finiteLowerCutoff_apply_entry_eq_sum_range_desc, Matrix.sum_apply] at this ⊢
  exact this

end LagrangianIntermittency
