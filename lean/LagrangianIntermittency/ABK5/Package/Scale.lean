module

public import AnomalousScaling.Exports.LagrangianP2

/-!
# An explicit percolation scale `Y_i(ε)`

*Lagrangian intermittency* uses `Y_i = Y_i(ε₀)` as an object (Proposition 4.5 defines
`Ξ_i(z) = 3^{max(Y_i(τ_zω), Y_i(−τ_zω))}`), while `percolation_GF_v2` only asserts `∃ Y`. Superdiffusion's
`percolationScaleTotal M Creg Cinj m ε` (the least scale beyond which no light path occurs) is dominated almost surely
by every witness `Yw` of the crossing property, so it inherits the tail bound and the crossing property. This module
proves that comparison; the combination with the other bounds is in `LagrangianIntermittency.ABK5.Package.P45`.
-/

public section

open Algsuperdiff.Section3 Algsuperdiff.Section5.Support Homogenization MeasureTheory
open scoped ENNReal

namespace LagrangianIntermittency

/-- **The canonical scale is below every witness.** If `Yw` has the almost-sure crossing property of Proposition 5.2
(a path from `cubeAt (m−n)` leaving `cubeAt (m−n+1)` meets at least `(3/4) 3^{m−n}` sites of `Q` for all
`n ≤ m − Yw`), then almost surely `omega` has eventually heavy paths and `percolationScaleTotal ≤ Yw`. -/
theorem liabk5_canonical_scale {d : ℕ} (M : ABKModel d) (Creg Cinj : ℝ) (m : ℤ) (ep : ℝ)
    (Yw : Cutoff.CutoffSample d → ℕ)
    (hcross : ∀ᵐ omega ∂(Cutoff.cutoffSampleLaw M).toMeasure, ∀ n : ℤ,
          n ≤ m - (Yw omega : ℤ) →
          ∀ (N : ℕ) (x : ℕ → Fin d → ℤ),
            Algsuperdiff.Section3.Provider.Percolation.IsLatticePath x N →
            x 0 ∈ Algsuperdiff.Section3.Provider.Percolation.cubeAt (m - n).toNat 0 →
            x N ∉ Algsuperdiff.Section3.Provider.Percolation.cubeAt ((m - n).toNat + 1) 0 →
            (3 / 4 : ℝ) * (3 : ℝ) ^ (m - n).toNat ≤
              ((qSiteCount M Creg Cinj n ep
                (Algsuperdiff.Section5.Percolation.pathSites N x) omega : ℕ) : ℝ)) :
    ∀ᵐ omega ∂(Cutoff.cutoffSampleLaw M).toMeasure,
        omega ∈ eventuallyHeavyPaths M Creg Cinj m ep ∧
          percolationScaleTotal M Creg Cinj m ep omega ≤ Yw omega := by
  filter_upwards [hcross] with omega homega
  have hY : ∀ k : ℕ, Yw omega ≤ k → omega ∉ lightQPathEvent M Creg Cinj m ep k := by
    intro k hk hmem
    obtain ⟨N, x, hpath, h0, hN, hlt⟩ := hmem
    have h1 := homega (m - (k : ℤ)) (by omega) N x hpath
      (by simpa using h0) (by simpa using hN)
    have hk' : (m - (m - (k : ℤ))).toNat = k := by omega
    rw [hk'] at h1
    exact absurd hlt (not_lt.2 h1)
  have hex : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → omega ∉ lightQPathEvent M Creg Cinj m ep k :=
    ⟨Yw omega, hY⟩
  refine ⟨hex, ?_⟩
  by_contra hlt
  push Not at hlt
  have hle : Yw omega + 1 ≤ percolationScaleTotal M Creg Cinj m ep omega := hlt
  exact (le_percolationScaleTotal_iff M Creg Cinj m ep hex (Yw omega + 1)).1 hle (Yw omega)
    (Nat.lt_succ_self _) hY

end LagrangianIntermittency
