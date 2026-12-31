module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Blocksetup.CutoffEllipticity
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity

/-! # The neutral adjoint coefficient in the ellipticity observable -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book Homogenization.Book.Ch02 MeasureTheory
open Interfaces.Blocksetup
open scoped Matrix.Norms.Elementwise

/-- Writing the adjoint coefficient with the negative skew gives exactly
the inverse lower ellipticity of the adjoint orientation. -/
theorem reinsertion_adjoint_lambdaSq {d : ℕ} (ν : {v : ℝ // 0 < v}) (Q : TriadicCube d)
    (k : C(Vec d, Mat d)) (hskew : ∀ x, (k x).transpose = -k x)
    (hneg : ∀ x, ((-k) x).transpose = -(-k) x) :
    lambdaSq Q (1 / 4) (.finite 2) (blockCenteredCoeffFamily ν 0 (-k) hneg false) =
      lambdaSq Q (1 / 4) (.finite 2) (blockCenteredCoeffFamily ν 0 k hskew true) := by
  apply lambdaSq_eq_ofAEEq
  intro R
  filter_upwards with x
  rw [SpontaneousStochasticity.Blocksetup.block_centeredCoeff_apply]
  change ν.1 • (1 : Mat d) + -k (x + 0) = _
  rw [blockCenteredCoeffFamily, Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField,
    Ch04.coeffOnOfAEEllipticOn_toCoeffField]
  change ν.1 • (1 : Mat d) + -k (x + 0) = ν.1 • (1 : Mat d) + (k (x + 0)).transpose
  rw [hskew]

end SpontaneousStochasticity.Reinsert
