module

public import IntermittentField.Frozen.Defs.cubeError
public import AnomalousScaling.SecondOrder.Crude.Chain

/-! # The two factors of the majorant of the backward chain (Proposition 4.3)

`liosc_A` is `exp(β max {0, N − δ #I})` (the weight `W_i` of Step 1, up to a deterministic factor),
`liosc_F` the mean gradient `|𝔹_{Q^{(i-3)}} ξ|` of the cell of scale `i - 3` (and the constant
`Top` beyond the last scale `J`). -/

public section

open Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace LagrangianIntermittency

open IntermittentField

/-- The exponential of the excess of the number of bad scales in `[j, min i J + Hb]`. -/
@[expose] noncomputable def liosc_A {d : ℕ} (M : ABKModel d) (ε β δ : ℝ) (Hb : ℕ)
    (n m J j i : ℤ) (y : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ :=
  Real.exp (β * max 0 ((((Finset.Icc j (min i J + Hb)).filter fun l ↦
    ε < cubeError M m (latticePt n y) l (1 / 32) ω).card : ℝ) -
      δ * (((min i J : ℤ) : ℝ) - j + Hb + 1)))

/-- The mean gradient of the cell of scale `i - 3` containing `y + □_n`, for `i ≤ J`; `Top` else. -/
@[expose] noncomputable def liosc_F {d : ℕ} (M : ABKModel d) (ξ : Vec d) (n m J : ℤ) (Top : ℝ)
    (i : ℤ) (y : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ :=
  haveI := neZero_of_model M
  if i ≤ J then Book.Ch02.vecNorm (cubeAverage M.nu_pos m 0 ω
    (cube (latticePt n (SecondOrder.soCentre n (i - 1) y)) (i - 3)) ξ) else Top

end LagrangianIntermittency
