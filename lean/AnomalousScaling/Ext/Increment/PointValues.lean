module

public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.neZero_of_model
/-!
# Point values for increment vectors

The objects of AZ, Section 14.2, lines 115–124. The solution values are limits of shrinking-ball
averages.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise Topology

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- Lebesgue measure on the shift cube `□_0`. -/
def shiftMeasure (d : ℕ) : Measure (cube (0 : Vec d) 0) :=
  Measure.comap Subtype.val volume

/-- The increment vector `𝐡_{V,y}` of `V = 3^n z + □_l` at the cell point `y = 3^n z'`, for the
shift `ϑ ∈ □_0`, the separation `r` and the unit direction `e'` (AZ `(e.inc.vector)`), with
point values the limits of shrinking-ball averages: `𝐡 · e_i = (F_i(y_ϑ + re') − F_i(y_ϑ)) / r`,
`F_i = F(V, e_i, 0; a_l)`, `y_ϑ = y + 3^n ϑ`. -/
def incrementVector [NeZero d] {ν : ℝ} (hν : 0 < ν) (n l : ℤ) (_hl : n + 2 ≤ l)
    (z z' : Fin d → ℤ) (_hz : z' - z ∈ cellIndex d n (l - 2)) (ϑ : cube (0 : Vec d) 0)
    (r : ℝ) (_hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    (e' : Vec d) (_he' : Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d) : Vec d :=
  let x₀ := latticePt n z' + (3 : ℝ) ^ n • ϑ.1
  let x₁ := x₀ + r • e'
  fun i ↦
    let u := TwoLevel.solutionFun (cube (latticePt n z) l) (cube_isDomain _ l)
      (coeffField ν l ω) (coeffField_isUniformlyElliptic hν l ω (cube_isDomain _ l).2.1)
      (Pi.single i 1) 0
    (limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ ⨍ y in Metric.ball x₁ ε, u y) -
      limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ ⨍ y in Metric.ball x₀ ε, u y)) / r

/-- `𝒟(l) = E ⨍_{y ∈ 3^nℤ^d ∩ □_{l−2}} |𝐡_{□_l, y}|^p` for the shift `ϑ`, `l ≥ L₀ = n + 2`
(AZ `(e.inc.vector)`). -/
def incrementCellStructure (M : ABKModel d) (n : ℤ) (r : ℝ)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    (ϑ : cube (0 : Vec d) 0) (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    (p : ℝ) (_hp : 2 ≤ p) (l : {l : ℤ // n + 2 ≤ l}) : ℝ≥0∞ :=
  haveI := neZero_of_model M
  ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (l.1 - 2)) fun y ↦
    Book.Ch02.vecNorm (incrementVector M.nu_pos n l.1 l.2 0 y (by simpa only [sub_zero] using y.2)
      ϑ r hr e' he' ω) ^ p) ∂M.P.toMeasure

end

end AnomalousScaling
