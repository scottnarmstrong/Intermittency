module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import ScalarMultifractal.Dimension.Local.Setting.Objects
public import ScalarMultifractal.ExceptionalLeaves.Transfer
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Genealogy.Descent.Startup
import ScalarMultifractal.WeightedRecursion.Averages

/-! # The fractional moment of the trace after a replacement (Lemma 5.6, (iv))

Source: `sections/05-dimension.tex:257-260`. With `ψ_a = 1_U |∇F_a|² + 2 · 1_{W∖U} |∇(F_a - F̃_a)|²`,
`|∇F_a|² ≤ 2|∇F̃_a|² + ψ_a` pointwise on the window `W`. By subadditivity of `t ↦ t^q` and Jensen's
inequality the average of `(tr 𝕐_Q)^q` over the cells `Q` for `ω` is at most `2^q` times the one for
`η` plus the `q`th power of the average of `(ν/σ̄) ∑_a ψ_a`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open AnomalousScaling AnomalousScaling.Prelim IntermittentField
open ScalarMultifractal.Dimension.Local

namespace ScalarMultifractal.ExceptionalLeaves

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem mul_vecNormSq_le {ν : ℝ} (hν : 0 ≤ ν) (u w : Vec d) :
    ν * vecNormSq u ≤ 2 * (ν * vecNormSq w) + 2 * (ν * vecNormSq (u - w)) := by
  have h := vecNormSq_add_le w (u - w)
  rw [add_sub_cancel] at h
  linarith only [mul_le_mul_of_nonneg_left h hν]

/-- `ν|∇F|² ≤ 2ν|∇F̃|² + 2ν|∇(F - F̃)|²`. -/
private theorem affineEnergy_le (M : ABKModel d) (z : Vec d) (m : ℤ) (ξ : Vec d)
    (ω η : ℤ → ShellField d) (y : Vec d) :
    affineEnergy M z m ξ ω y ≤ 2 * affineEnergy M z m ξ η y + 2 * affineEnergyDiff M z m ξ ω η y :=
  mul_vecNormSq_le M.nu_pos.le _ _

/-- The trace of the energy tensor of the window is the average of the energies. -/
private theorem trace_eq (M : ABKModel d) (z : Vec d) (m : ℤ) (Q : Set (Vec d))
    (ω : ℤ → ShellField d) : Matrix.trace (windowEnergyTensor M z m Q ω) =
      (sigmaBar M m)⁻¹ * ∑ a, volumeAverage Q (affineEnergy M z m (Pi.single a 1) ω) :=
  trace_windowEnergyTensor M z m Q ω

/-- **The replacement in the bottom condition.** If on the window `W = z + □_{l+2}` the energy of the
affine solutions for `ω` on `U` and that of the differences on `W ∖ U` are together at most `B`, then
the average over the cells `Q` of `z + □_l` of `(tr 𝕐_Q(ω))^q` is at most `2^q` times the one for `η`
plus `(2dB/(σ̄_{l+2} |□_l|))^q`. -/
theorem cellAvg_trace_rpow_le (M : ABKModel d) (z : Vec d) {l n : ℤ} (hn : n ≤ l) {q B : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {ω η : ℤ → ShellField d} {U : Set (Vec d)} (hU : MeasurableSet U)
    (hUW : U ⊆ cube z (l + 2))
    (hω : ∀ a, IntegrableOn (affineEnergy M z (l + 2) (Pi.single a 1) ω) (cube z (l + 2)))
    (hη : ∀ a, IntegrableOn (affineEnergy M z (l + 2) (Pi.single a 1) η) (cube z (l + 2)))
    (hδ : ∀ a, IntegrableOn (affineEnergyDiff M z (l + 2) (Pi.single a 1) ω η) (cube z (l + 2)))
    (hB : ∀ a, (∫ y in U, affineEnergy M z (l + 2) (Pi.single a 1) ω y) +
      (∫ y in cube z (l + 2) \ U, affineEnergyDiff M z (l + 2) (Pi.single a 1) ω η y) ≤ B) :
    (cellAvg (cellIndex d n l) fun y ↦
        Matrix.trace (windowEnergyTensor M z (l + 2) (cube (z + latticePt n y) n) ω) ^ q) ≤
      2 ^ q * (cellAvg (cellIndex d n l) fun y ↦
        Matrix.trace (windowEnergyTensor M z (l + 2) (cube (z + latticePt n y) n) η) ^ q) +
      ((sigmaBar M (l + 2))⁻¹ * (((3 : ℝ) ^ l) ^ d)⁻¹ * (2 * d * B)) ^ q := by
  set W := cube z (l + 2) with hW
  have hWm : MeasurableSet W := (cube_isDomain z _).1.measurableSet
  have hσ : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  have hS := finite_cellIndex d n l
  let φ (a : Fin d) (y : Vec d) : ℝ := U.indicator (affineEnergy M z (l + 2) (Pi.single a 1) ω) y +
    2 * (W \ U).indicator (affineEnergyDiff M z (l + 2) (Pi.single a 1) ω η) y
  let Ψ (y : Vec d) : ℝ := (sigmaBar M (l + 2))⁻¹ * ∑ a, φ a y
  have hφ0 (a : Fin d) (y : Vec d) : 0 ≤ φ a y :=
    add_nonneg (Set.indicator_nonneg (fun y _ ↦ affineEnergy_nonneg _ _ _ _ _ y) y)
      (mul_nonneg zero_le_two (Set.indicator_nonneg (fun y _ ↦ affineEnergyDiff_nonneg _ _ _ _ _ _ y) y))
  have hφi (a : Fin d) : IntegrableOn (φ a) W :=
    ((hω a).indicator hU).add (((hδ a).indicator (hWm.diff hU)).const_mul 2)
  have hΨ0 (y : Vec d) : 0 ≤ Ψ y :=
    mul_nonneg (inv_nonneg.2 hσ.le) (Finset.sum_nonneg fun a _ ↦ hφ0 a y)
  have hΨi : IntegrableOn Ψ W := (integrable_finsetSum _ fun a _ ↦ hφi a).const_mul _
  have hle (a : Fin d) (y : Vec d) (hy : y ∈ W) : affineEnergy M z (l + 2) (Pi.single a 1) ω y ≤
      2 * affineEnergy M z (l + 2) (Pi.single a 1) η y + φ a y := by
    by_cases hyU : y ∈ U
    · simp only [φ, Set.indicator_of_mem hyU, Set.indicator_of_notMem (fun h : y ∈ W \ U ↦ h.2 hyU)]
      linarith only [affineEnergy_nonneg M z (l + 2) (Pi.single a 1) η y]
    · have e : (W \ U).indicator (affineEnergyDiff M z (l + 2) (Pi.single a 1) ω η) y =
          affineEnergyDiff M z (l + 2) (Pi.single a 1) ω η y :=
        Set.indicator_of_mem (show y ∈ W \ U from ⟨hy, hyU⟩) _
      simp only [φ, Set.indicator_of_notMem hyU, zero_add, e]
      exact affineEnergy_le M z (l + 2) _ ω η y
  have hlW : cube z l ⊆ W := TwoLevel.chainA_cube_subset z (by lia)
  have hQ (y : cellIndex d n l) : cube (z + latticePt n y) n ⊆ W :=
    ((cube_cellPartition hn z).2.1 y y.2).trans hlW
  -- one cell
  have hcell (y : cellIndex d n l) :
      Matrix.trace (windowEnergyTensor M z (l + 2) (cube (z + latticePt n y) n) ω) ≤
        2 * Matrix.trace (windowEnergyTensor M z (l + 2) (cube (z + latticePt n y) n) η) +
          volumeAverage (cube (z + latticePt n y) n) Ψ := by
    have hQm : MeasurableSet (cube (z + latticePt n y) n) := (cube_isDomain _ _).1.measurableSet
    have e : volumeAverage (cube (z + latticePt n y) n) Ψ =
        (sigmaBar M (l + 2))⁻¹ * ∑ a, volumeAverage (cube (z + latticePt n y) n) (φ a) := by
      simp only [volumeAverage, Ψ, integral_const_mul,
        integral_finsetSum _ fun a _ ↦ (hφi a).mono_set (hQ y), ← Finset.mul_sum]
      ring
    rw [trace_eq, trace_eq, e, mul_left_comm, ← mul_add, Finset.mul_sum Finset.univ _ 2,
      ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (inv_nonneg.2 hσ.le)
    have i := setIntegral_mono_on ((hω a).mono_set (hQ y))
      ((((hη a).mono_set (hQ y)).const_mul 2).add ((hφi a).mono_set (hQ y))) hQm
      fun p hp ↦ hle a p (hQ y hp)
    rw [integral_add' (((hη a).mono_set (hQ y)).const_mul 2) ((hφi a).mono_set (hQ y)),
      integral_const_mul] at i
    simp only [volumeAverage]
    rw [mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left i (inv_nonneg.2 ENNReal.toReal_nonneg)
  have hΨB : volumeAverage (cube z l) Ψ ≤
      (sigmaBar M (l + 2))⁻¹ * (((3 : ℝ) ^ l) ^ d)⁻¹ * (2 * d * B) := by
    have h₁ : ∫ y in W, Ψ y ≤ (sigmaBar M (l + 2))⁻¹ * (2 * d * B) := by
      simp only [Ψ]
      rw [integral_const_mul, integral_finsetSum _ fun a _ ↦ hφi a]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_card_nsmul _ _ (2 * B) fun a _ ↦ ?_).trans_eq ?_)
        (inv_nonneg.2 hσ.le)
      · have i₁ : ∫ y in W, φ a y = (∫ y in U, affineEnergy M z (l + 2) (Pi.single a 1) ω y) +
            2 * ∫ y in W \ U, affineEnergyDiff M z (l + 2) (Pi.single a 1) ω η y := by
          simp only [φ]
          rw [integral_add ((hω a).indicator hU) (((hδ a).indicator (hWm.diff hU)).const_mul 2),
            integral_const_mul, setIntegral_indicator hU, setIntegral_indicator (hWm.diff hU),
            Set.inter_eq_right.2 hUW, Set.inter_eq_right.2 Set.sdiff_subset]
        have i₂ : 0 ≤ ∫ y in U, affineEnergy M z (l + 2) (Pi.single a 1) ω y :=
          integral_nonneg fun y ↦ affineEnergy_nonneg _ _ _ _ _ y
        rw [i₁]
        linarith only [hB a, i₂]
      · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    rw [volumeAverage, TwoLevel.chain_volume_cube, mul_right_comm, mul_comm (_ * _)]
    exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set hΨi (.of_forall hΨ0)
      (.of_forall hlW)).trans h₁) (by positivity)
  have ht (ζ : ℤ → ShellField d) (y : cellIndex d n l) :=
    trace_windowEnergyTensor_nonneg M z (l + 2) (cube (z + latticePt n y) n) ζ
  refine (dpair_cellAvg_mono hS (g := fun y ↦ 2 ^ q * Matrix.trace (windowEnergyTensor M z (l + 2)
    (cube (z + latticePt n y) n) η) ^ q + volumeAverage (cube (z + latticePt n y) n) Ψ ^ q)
    fun y ↦ ?_).trans ?_
  · have hv : 0 ≤ volumeAverage (cube (z + latticePt n y) n) Ψ := compare_average_nonneg hΨ0
    rw [← Real.mul_rpow zero_le_two (ht η y)]
    exact (Real.rpow_le_rpow (ht ω y) (hcell y) hq.1.le).trans
      (Real.rpow_add_le_add_rpow (mul_nonneg zero_le_two (ht η y)) hv hq.1.le hq.2.le)
  · rw [gndesc_cellAvg_add hS, dpair_cellAvg_const_mul hS]
    exact add_le_add le_rfl ((WeightedRecursion.cellAvg_volumeAverage_rpow_le hn hq hΨ0 z
      (hΨi.mono_set hlW)).trans (Real.rpow_le_rpow (compare_average_nonneg hΨ0) hΨB hq.1.le))

end ScalarMultifractal.ExceptionalLeaves
