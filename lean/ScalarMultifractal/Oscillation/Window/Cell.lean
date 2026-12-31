module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Weighted.Defs.Window
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Maximal.Geometry
import IntermittentField.Exponents.Oscillation.Pow

/-!
# The largest cell gradient of a cell, and its window

`sections/06-pressure.tex:113-115` (proof of Proposition 6.5(a)). For a cell `I = 3^{-m} y + □_{-m}` the number
`L_j(I) = max {|𝔹_Q ξ| : Q ∈ 𝒞_{-m-j}(I)}` is `cellMax y (-m) (-m-j) B`, where `B c` is the average of the gradient
over the cell of centre `c` (`ν > 0`), or `𝔹_Q ξ` (`ν = 0`). The window of `I` is `cellWindow m y`: rotation `1`,
inner cube `I`, cube `W = 9 I`, of scale `2 - m` (*The intermittent field*'s window `w` of scale `l` has the inner
cube of scale `l - 2`).
-/

public section

open Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Window

variable {d : ℕ}

/-- `max |B_Q|` over the cells `Q` of scale `n` of the lattice cube `3^k z + □_k`, for a vector `B c` attached to
the cell of centre `c`. With `k = -m`, `n = -m - j` it is `L_j(I)` of *The multifractal structure*. -/
@[expose] noncomputable def cellMax (z : Fin d → ℤ) (k n : ℤ) (B : Vec d → Vec d) : ℝ≥0∞ :=
  ⨆ y ∈ cellIndex d n k, ENNReal.ofReal (vecNorm (B (latticePt k z + latticePt n y)))

/-- The window of the cell `I = 3^{-m} y + □_{-m}`: its inner cube is `I` and its cube is `9 I`. -/
@[expose] noncomputable def cellWindow (m : ℕ) (y : Fin d → ℤ) : Window d where
  rot := 1
  centre := latticePt (-(m : ℤ)) y
  scale := 2 - m
  centre_mem := ⟨y, by rw [latticePt]; congr 2; ring⟩

/-- The cube of the window of `I` is `9 I`. -/
theorem cellWindow_carrier (m : ℕ) (y : Fin d → ℤ) :
    (cellWindow m y).carrier = cube (latticePt (-(m : ℤ)) y) (2 - m) :=
  exmax_carrier_of_rot_one rfl

/-- The power `t` of the largest cell average of a field `G` on the cells of depth `j` of `I` is at most
`d^{t-1} 3^{dj}` times the sum over the coordinates `e_a` of the cell moments of order `t` of the window of `I`,
as `#𝒞_{-m-j}(I) = 3^{dj}`. -/
theorem cellMax_rpow_le_sum_windowCellMoment [NeZero d] (m j : ℕ) (y : Fin d → ℤ) (G : Vec d → Vec d) {t : ℝ} (ht : 1 ≤ t) :
    cellMax y (-(m : ℤ)) (-((m : ℤ) + j)) (fun c ↦ volumeAverageVec (cube c (-((m : ℤ) + j))) G) ^ t ≤
      ENNReal.ofReal ((d : ℝ) ^ (t - 1) * 3 ^ (d * j)) * ∑ a : Fin d,
        ENNReal.ofReal (windowCellMoment (-((m : ℤ) + j)) (Pi.single a 1) t (cellWindow m y) G) := by
  have ht0 : 0 < t := by linarith
  have hfin := finite_cellIndex_window (d := d) (show -((m : ℤ) + j) ≤ -(m : ℤ) by omega)
  have hs : (cellWindow m y).scale - 2 = -(m : ℤ) := by simp [cellWindow]
  have hrot : ((cellWindow m y).rot : Mat d) = 1 := rfl
  set F : Fin d → (Fin d → ℤ) → ℝ := fun a z ↦ |volumeAverageVec (cube (latticePt (-(m : ℤ)) y +
    latticePt (-((m : ℤ) + j)) z) (-((m : ℤ) + j))) G a| ^ t with hF
  have hF0 : ∀ a z, 0 ≤ F a z := fun a z ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hw : ∀ a, windowCellMoment (-((m : ℤ) + j)) (Pi.single a 1) t (cellWindow m y) G =
      (∑ z ∈ hfin.toFinset, F a z) / 3 ^ (d * j) := fun a ↦ by
    unfold windowCellMoment
    rw [hs, finsum_mem_eq_finite_toFinset_sum _ hfin, TwoLevel.ncard_cellIndex_eq_pow (by omega),
      show (-(m : ℤ) - -((m : ℤ) + j)).toNat = j by omega]
    push_cast
    refine congrArg (· / _) (Finset.sum_congr rfl fun z _ ↦ ?_)
    rw [hrot, compare_rotCube_one, show matVecMul (1 : Mat d) (Pi.single a 1) = Pi.single a 1 from Matrix.one_mulVec _]
    simp only [F, latticePt, cellWindow, vecDot, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ windowCellMoment_nonneg _ _ _ _ _,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.le_rpow_inv_iff ht0]
  refine iSup₂_le fun z hz ↦ ?_
  rw [ENNReal.le_rpow_inv_iff ht0, ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) ht0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [hw]
  rw [← Finset.sum_div, mul_assoc, mul_div_cancel₀ _ (by positivity)]
  set v := volumeAverageVec (cube (latticePt (-(m : ℤ)) y + latticePt (-((m : ℤ) + j)) z) (-((m : ℤ) + j))) G
  refine (exosc_vecNorm_rpow_le v ht).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (by positivity))
  exact Finset.single_le_sum (f := F a) (fun z _ ↦ hF0 a z) (hfin.mem_toFinset.2 hz)

end ScalarMultifractal.Oscillation.Window
