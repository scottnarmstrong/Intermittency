module

public import AnomalousScaling.Weighted.Defs.Maximal
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Ext.Range.Choice
import AnomalousScaling.Weighted.Basic.Means
import AnomalousScaling.Weighted.Basic.Homogeneity
import LagrangianIntermittency.Floor.Range.Cell
import QuenchedIntermittency.Moments.Window.Spatial.Cells

/-! # The cell-gradient error in a comparison window -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency.Window

/-- An admissible remainder of normalized size at most `B` has cell-gradient
error at every positive order at most `(√d * B)^p` times the sum of the coordinate maximal observables.
The extended nonnegative form also covers an infinite maximal observable. -/
theorem qiwinlowB_window_gradient_error_of_pos {d : ℕ} [NeZero d] {n l : ℤ} {V : Window d}
    (hrot : V.rot = 1) (hn : n + 2 ≤ V.scale) (hl : V.scale ≤ l)
    {z : Fin d → ℤ} (hz : latticePt n z = V.centre) {p B : ℝ} (hp : 0 < p) (hB : 0 ≤ B)
    (M : ABKModel d) (Cδ : ℝ) (ω : ℤ → ShellField d)
    {ψ : H1Function V.carrier} {g : Vec d → Vec d}
    (ha : IsUniformlyElliptic V.carrier (coeffField M.nu V.scale ω))
    (hψ : IsAdmissiblePair V (coeffField M.nu V.scale ω) ψ g)
    (hsize : normalizedSize (sigmaBar M) Cδ V.scale V.carrier ψ.toFun g ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (cellAvg {y | latticePt n y ∈ cube V.centre (V.scale - 2)} fun y ↦
      vecNorm (volumeAverageVec (cube (latticePt n y) n) ψ.grad) ^ p) ≤
      ENNReal.ofReal ((Real.sqrt d * B) ^ p) *
        ∑ i : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p l V ω := by
  let I := cellIndex d n (V.scale - 2)
  let : Fintype I := (finite_cellIndex_window (show n ≤ V.scale - 2 by omega)).fintype
  let G (y : I) := volumeAverageVec (cube (latticePt n (z + y.1)) n) ψ.grad
  let F (i : Fin d) := windowCellMoment n (Pi.single i 1) p V ψ.grad
  have havg : ∀ i, F i = (∑ y : I, |vecDot (Pi.single i 1) (G y)| ^ p) / I.ncard := fun i ↦
    windowCellMoment_eq_of_rot_one hrot hz.symm _ _ _
  have hF (i : Fin d) : 0 ≤ F i := by
    rw [havg]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)
  rw [Moments.qiwinB2_cellAvg_eq V hz (fun y ↦
    vecNorm (volumeAverageVec (cube (latticePt n y) n) ψ.grad) ^ p),
    ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  have hsum : (∑ y : I, vecNorm (G y) ^ p) / I.ncard ≤ (Real.sqrt d) ^ p * ∑ i, F i := by
    simp_rw [havg, ← Finset.sum_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_neZero d)
    by_cases hp₂ : p ≤ 2
    · have hcoord := Constants.vecNorm_rpow_le_sum_abs_rpow (G y) hp hp₂
      simp only [← vecDot_single_left] at hcoord
      exact hcoord.trans (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Real.one_le_rpow (Real.one_le_sqrt.2 hd) hp.le))
    · refine (LagrangianIntermittency.lirange_vecNorm_rpow_le (G y) (le_of_not_ge hp₂)).trans ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg d)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hd (by linarith))
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hc (i : Fin d) : ENNReal.ofReal (F i) ≤ ENNReal.ofReal B ^ p *
      flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p l V ω := by
    have hi : (Pi.single i (1 : ℝ) : Vec d) ≠ 0 := by
      intro h
      simpa only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] using congrFun h i
    refine (ofReal_windowCellMoment_le_maximalObservable (sigmaBar M) Cδ hi hp hn ha hψ).trans ?_
    exact mul_le_mul' (ENNReal.rpow_le_rpow hsize hp.le)
      (Finset.le_sup (f := fun m ↦ maximalObservable (sigmaBar M) Cδ n (Pi.single i 1)
        p V (coeffField M.nu m ω)) (Finset.mem_Icc.2 ⟨le_rfl, hl⟩))
  simp_rw [add_comm _ z]
  refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
  rw [Real.mul_rpow (Real.sqrt_nonneg _) hB, ENNReal.ofReal_mul (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
    ENNReal.ofReal_mul (Real.rpow_nonneg (Real.sqrt_nonneg _) _), mul_assoc,
    ← ENNReal.ofReal_rpow_of_nonneg hB hp.le, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hF i)]
  refine mul_le_mul' le_rfl ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hc i

/-- An admissible remainder of normalized size at most `B` has cell-gradient
error at most `(√d * B)^p` times the sum of the coordinate maximal observables.
The extended nonnegative form also covers an infinite maximal observable. -/
theorem qiwinlowB_window_gradient_error {d : ℕ} [NeZero d] {n l : ℤ} {V : Window d}
    (hrot : V.rot = 1) (hn : n + 2 ≤ V.scale) (hl : V.scale ≤ l)
    {z : Fin d → ℤ} (hz : latticePt n z = V.centre) {p B : ℝ} (hp : 2 ≤ p) (hB : 0 ≤ B)
    (M : ABKModel d) (Cδ : ℝ) (ω : ℤ → ShellField d)
    {ψ : H1Function V.carrier} {g : Vec d → Vec d}
    (ha : IsUniformlyElliptic V.carrier (coeffField M.nu V.scale ω))
    (hψ : IsAdmissiblePair V (coeffField M.nu V.scale ω) ψ g)
    (hsize : normalizedSize (sigmaBar M) Cδ V.scale V.carrier ψ.toFun g ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (cellAvg {y | latticePt n y ∈ cube V.centre (V.scale - 2)} fun y ↦
      vecNorm (volumeAverageVec (cube (latticePt n y) n) ψ.grad) ^ p) ≤
      ENNReal.ofReal ((Real.sqrt d * B) ^ p) *
        ∑ i : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p l V ω := by
  exact qiwinlowB_window_gradient_error_of_pos hrot hn hl hz (zero_lt_two.trans_le hp) hB
    M Cδ ω ha hψ hsize

end QuenchedIntermittency.Window
