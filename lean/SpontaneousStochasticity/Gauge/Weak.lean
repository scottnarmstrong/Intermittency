module

public import Homogenization.Sobolev.H1.Definitions
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import Homogenization.Ambient.BlockMatrix

/-! # Constant skew gauges in weak pairings -/

public section

namespace SpontaneousStochasticity.Gauge

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Provider.ExcessDecay

/-- The constant-skew pairing in (3.6), for the Sobolev carriers on (U). -/
theorem integral_constantSkew_eq_zero {d : ℕ} {U : Set (Vec d)} {c : Mat d}
    (hc : matTranspose c = -c) (u : H1Function U) (phi : H10Function U) :
    ∫ x in U, vecDot (phi.toH1Function.grad x) (matVecMul c (u.grad x)) ∂volume = 0 := by
  simp_rw [vecDot_comm (phi.toH1Function.grad _) (matVecMul c (u.grad _))]
  exact integral_vecDot_matVecMul_skew_h10 hc u phi

end SpontaneousStochasticity.Gauge
