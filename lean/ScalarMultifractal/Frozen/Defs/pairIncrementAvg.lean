module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Prelim.Pullback.Measurable

/-! # `pairIncrementAvg`

Source: *The multifractal structure*, `sections/01-setting.tex:32`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- `J_N(p)` of a function `u` with values in a normed group (e.setting.EGJ, `01-setting.tex:32`),
for `p > 0` and `N ≥ 2`: the average over the cells `Q = 3^{−N} y + □_{−N}` of `𝒞_{−N}(A_*)`
(indices `y ∈ cellIndex d (−N) (−2)`) of `⨍_{9Q} ⨍_{9Q} |u(x) − u(x′)|^p / ℓ(9Q)^p dx dx′`, where
`9Q = 3^{−N} y + □_{2−N}` and `ℓ(9Q) = 3^{2−N}`. Computed in `[0, ∞]` (`lintegral`). -/
@[expose] def pairIncrementAvg {E : Type*} [NormedAddCommGroup E] (u : Vec d → E) (p : ℝ)
    (_hp : 0 < p) (N : ℤ) (_hN : 2 ≤ N) : ℝ≥0∞ :=
  (∑ y ∈ (finite_cellIndex d (-N) (-2)).toFinset,
      (volume (cube (latticePt (-N) y) (2 - N)))⁻¹ * (volume (cube (latticePt (-N) y) (2 - N)))⁻¹ *
        ∫⁻ x in cube (latticePt (-N) y) (2 - N), ∫⁻ x' in cube (latticePt (-N) y) (2 - N),
          ENNReal.ofReal (‖u x - u x'‖ ^ p / ((3 : ℝ) ^ (2 - N)) ^ p)) /
    ((finite_cellIndex d (-N) (-2)).toFinset.card : ℝ≥0∞)

end

end ScalarMultifractal
