module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm

/-!
# Matrix operator norm for *The intermittent field*

Re-export of `Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm` for `IntermittentField`. The
exported API includes `matrixOperatorNorm`, `matrixOperatorNorm_mul_le`,
`matrixOperatorNorm_nonneg`, `vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm`,
`abs_vecDot_matVecMul_le_matrixOperatorNorm_mul_vecNormSq` and the neighbouring lemmas.

Used in *The intermittent field*, Corollary 3.9 at `ν = 0` (`IntermittentField/Zero/Dissipation/`),
in the equipartition transfer (source 09:6).

No statement is restated here: the module consists of the public import only.
-/
