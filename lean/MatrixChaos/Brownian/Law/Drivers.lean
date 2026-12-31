module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.leftBrownian
import MatrixChaos.Brownian.Law.Euler
import MatrixChaos.Frozen.brownianSL_spec
import MatrixChaos.Frozen.leftBrownian_spec

/-! # The laws of `𝐇` and `𝐅` do not depend on the driver

The finite-dimensional distributions of the left Brownian motion and of `brownianSL` are the same
for any two Brownian motions on `sl(d)` with the same covariance.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ}

/-- The finite-dimensional laws of the left Brownian motion do not depend on the driver. -/
theorem IsSlBrownian.identDistrib_leftBrownian_fdd {σS2 σΩ2 : ℝ}
    (hG : IsSlBrownian P G σS2 σΩ2) (hG' : IsSlBrownian P' G' σS2 σΩ2) (β : ℝ) {n : ℕ}
    (t : Fin n → ℝ≥0) :
    IdentDistrib (fun ω i => leftBrownian hG β (t i) ω) (fun ω i => leftBrownian hG' β (t i) ω)
      P P' := by
  refine Brownian.identDistrib_eulerLimit_of_fdd (fun i m => uniformPartition (t i) (2 ^ m))
    (B := fun s ω => β • G s ω) (B' := fun s ω => β • G' s ω) ?_ ?_ ?_
  · intro m s u
    simpa only [smul_sub] using Brownian.identDistrib_brownianIncrements hG hG' β s u
  · intro i
    simpa only [eulerProduct_eq_eulerProd] using (leftBrownian_spec hG β (t i)).1
  · intro i
    simpa only [eulerProduct_eq_eulerProd] using (leftBrownian_spec hG' β (t i)).1

/-- The finite-dimensional laws of `brownianSL` do not depend on the driver. -/
theorem IsSlBrownian.identDistrib_brownianSL_fdd
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (hG' : IsSlBrownian P' G' (1 / 2) (1 / 2))
    {n : ℕ} (t : Fin n → ℝ≥0) :
    IdentDistrib (fun ω i => brownianSL hG (t i) ω) (fun ω i => brownianSL hG' (t i) ω) P P' := by
  refine TendstoInL2.identDistrib_pi (fun i => (brownianSL_spec hG (t i)).1)
    (fun i => (brownianSL_spec hG' (t i)).1) fun m => ?_
  simpa only [eulerProductRight, meshIncrement, List.map_map, Function.comp_def, one_smul] using
    Brownian.identDistrib_incrementProducts
      (fun i => (List.range (2 ^ m)).map fun j : ℕ =>
        ((j : ℝ≥0) * t i / (2 ^ m : ℕ), ((j : ℝ≥0) + 1) * t i / (2 ^ m : ℕ))) 1
      (fun s u => by
        simpa only [one_smul] using Brownian.identDistrib_brownianIncrements hG hG' 1 s u)

end MatrixChaos
