module

public import AnomalousScaling.SecondOrder.Crude.Chain
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import ScalarMultifractal.Thin.Block.Tiles
import AnomalousScaling.Prelim.Pullback.Environment
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Ext.Setting.CellAverage
import IntermittentField.Ext.Setting.NestedEnergy
import IntermittentField.Genealogy.Translated.Polar
import MatrixChaos.Common.Euler.MomentsQ.Increment
import ScalarMultifractal.Thin.Block.Geometry

/-! # The probability bounds for the tiles (Lemma 9.6, (i) and (ii))

Source: `sections/09-thin.tex:78`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- The energy tensor of a cell of the block `x + □_r` is that of the block at the origin in the
translated environment. -/
private theorem window_cell_eq (M : ABKModel d) (x : Vec d) {n r : ℤ} (hn : n ≤ r) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n r) (ω : ℤ → ShellField d) :
    windowEnergyTensor M x (r + 2) (cube (x + latticePt n y) n) ω =
      energyTensor M (r + 2) (cube (latticePt n y) n) (envPull 1 x ω) := by
  refine windowEnergyTensor_add M x _ (r + 2) n ?_ ω
  have := cube_cell_subset (0 : Vec d) (k := r + 2) (by omega) (IntermittentField.quenched_cellIndex_mono (by omega) hy)
  rwa [zero_add] at this

private theorem measurable_cell (M : ABKModel d) {n r : ℤ} (hn : n ≤ r) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n r) :
    Measurable fun ω ↦ energyTensor M (r + 2) (cube (latticePt n y) n) ω := by
  have := cube_cell_subset (0 : Vec d) (k := r + 2) (by omega) (IntermittentField.quenched_cellIndex_mono (by omega) hy)
  rw [zero_add] at this
  exact Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    gncells_measurable_energyTensor M (r + 2) n _ this i j

/-- An average close in `L²` to a constant at least `p` is at least `p/2` with high probability. -/
private theorem measure_lt_half_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → ℝ}
    {c p ε : ℝ} (hp : 0 < p) (hc : p ≤ c) (hε : 0 < ε)
    (h : eLpNorm (fun ω ↦ A ω - c) 2 P < ENNReal.ofReal (p / 2 * √ε)) :
    P {ω | A ω < p / 2} ≤ ENNReal.ofReal ε := by
  have h0 : ENNReal.ofReal (p / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hp)).ne'
  have hm := meas_ge_le_mul_pow_eLpNorm_enorm P two_ne_zero ENNReal.ofNat_ne_top
    (f := fun ω ↦ A ω - c) h0 (by simp)
  refine (measure_mono fun ω (hω : _ < _) ↦ ?_).trans (hm.trans ?_)
  · rw [Set.mem_ofPred_eq, Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_sub_comm]
    exact le_trans (by linarith only [hω, hc]) (le_abs_self _)
  · calc _ ≤ (ENNReal.ofReal (p / 2))⁻¹ ^ (2 : ℝ≥0∞).toReal *
          ENNReal.ofReal (p / 2 * √ε) ^ (2 : ℝ≥0∞).toReal := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_mul (half_pos hp).le, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat,
          ENNReal.rpow_ofNat, mul_pow, ← mul_assoc, ← mul_pow,
          ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_pow, one_mul,
          ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hε.le]

/-- **The bound (i) of Lemma 9.6 for one slope family.** If the band has probability at least `p` for
the matrix Brownian motion at height `L`, then with high probability the sum of the cutoffs over the
cells of scale `n` of a block of scale `r` is at least `p/2` times the number of cells. -/
theorem exists_tile_average (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {L : ℝ}
    (hL : 0 ≤ L) {x θ B : ℝ} (hθL : 0 < θ * L) (hB : 0 < B) (S : ι → Vec d) {p : ℝ} (hp : 0 < p)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Mat d} (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (hband : haveI : NeZero d := ⟨by omega⟩
      let Y := fun ω ↦ Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
      ENNReal.ofReal p ≤ P₀ {ω | Real.exp ((x - θ / 2) * L) ≤ quadForm S (Y ω) ∧
        quadForm S (Y ω) ≤ Real.exp ((x + θ / 2) * L) ∧ MatrixChaos.frobNorm (Y ω) ≤ B})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (γ : ℝ) (M : ABKModel d) (x₀ : Vec d) (n r : ℤ), 0 < γ → γ ≤ δ →
      IsShellModel M γ cstar → IsRotationInvariant M → n ≤ r →
      molecularRatio M.nu γ cstar (n + 2) ≤ δ → |γ * ((r : ℝ) - n) * Real.log 3 - L| ≤ δ →
      M.P.toMeasure {ω | ∑ y ∈ cellFin d n r, bandCut x θ L B S
        (windowEnergyTensor M x₀ (r + 2) (cube (x₀ + latticePt n y) n) ω) <
          p / 2 * (cellFin d n r).card} ≤ ENNReal.ofReal ε := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨δ, hδ, -, h⟩ := IntermittentField.Setting.exists_cellAvg_L2_near_depth hd hc hL
    (fun z ↦ bandCut x θ L B S z.2) ((continuous_bandCut x θ L B S).comp continuous_snd)
    ⟨1, 1, fun z ↦ by
      rw [abs_of_nonneg (bandCut_nonneg ..), one_mul, Real.rpow_one]
      exact (bandCut_le_one ..).trans (le_add_of_nonneg_right (norm_nonneg _))⟩
    (ENNReal.ofReal_pos.2 (by positivity : 0 < p / 2 * √ε))
  refine ⟨δ, hδ, fun γ M x₀ n r hγ hγδ hM hR hn hρ ht ↦ ?_⟩
  obtain ⟨hint, hL2⟩ := h Ω₀ P₀ G₀ hG₀ γ M (r + 2) n hγ hγδ hM hR (by omega) hρ (by
    push_cast; rwa [show (r : ℝ) + 2 - n - 2 = r - n by ring])
  rw [add_sub_cancel_right] at hL2
  let Y (ω : Ω₀) : Mat d := Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
  have hmean : p ≤ ∫ ω, bandCut x θ L B S (Y ω) ∂P₀ := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ bandCut_nonneg x θ L B S (Y ω)) hint 1
    rw [one_mul] at hm
    refine le_trans ?_ hm
    refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 ?_
    exact hband.trans (measure_mono fun ω hω ↦ (bandCut_eq_one hθL hB hω.1 hω.2.1 hω.2.2).ge)
  have hcard : (0 : ℝ) < (cellFin d n r).card := Nat.cast_pos.2 (card_cellFin_pos d hn)
  let A (ω : ℤ → ShellField d) : ℝ := (∑ y ∈ cellFin d n r, bandCut x θ L B S
    (energyTensor M (r + 2) (cube (latticePt n y) n) ω)) / (cellFin d n r).card
  have hA : Measurable A := (Finset.measurable_sum _ fun y hy ↦
    (continuous_bandCut x θ L B S).measurable.comp
      (measurable_cell M hn (mem_cellFin.1 hy))).div_const _
  have hAeq (ω : ℤ → ShellField d) := cellAvg_eq_sum n r fun y ↦ bandCut x θ L B S
    (energyTensor M (r + 2) (cube (latticePt n y) n) ω)
  simp only [hAeq] at hL2
  have key := measure_lt_half_le hp hmean hε hL2
  rw [← measure_envPull_preimage M hR x₀ (measurableSet_lt hA measurable_const)] at key
  refine (measure_mono fun ω (hω : _ < _) ↦ ?_).trans key
  rw [Finset.sum_congr rfl fun y hy ↦ by rw [window_cell_eq M x₀ hn (mem_cellFin.1 hy) ω]] at hω
  exact (div_lt_iff₀ hcard).2 hω

/-- **The bound (ii) of Lemma 9.6.** With high probability, for at most a fraction `β` of the cells of
scale `n` of a block of scale `r` the energy tensor differs by more than `w` from that of the tile of
scale `n + j` which contains the cell. -/
theorem exists_tile_comparison (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {L : ℝ}
    (hL : 0 ≤ L) (j : ℕ) {w β ε : ℝ} (hw : 0 < w) (hβ : 0 < β) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (γ : ℝ) (M : ABKModel d) (x₀ : Vec d) (n r : ℤ), 0 < γ → γ ≤ δ →
      IsShellModel M γ cstar → IsRotationInvariant M → n + j ≤ r →
      molecularRatio M.nu γ cstar (n + 2) ≤ δ → |γ * ((r : ℝ) - n) * Real.log 3 - L| ≤ δ →
      M.P.toMeasure {ω | β * (cellFin d n r).card < (((cellFin d n r).filter fun y ↦
        w < MatrixChaos.frobNorm
          (windowEnergyTensor M x₀ (r + 2) (cube (x₀ + latticePt n y) n) ω -
            windowEnergyTensor M x₀ (r + 2) (cube (x₀ + latticePt n
              (SecondOrder.soCentre n (n + j + 2) y)) (n + j)) ω)).card : ℝ)} ≤
        ENNReal.ofReal ε := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨δ, hδ, -, h⟩ := IntermittentField.Setting.exists_integral_cellAvg_tile_energy_sub_sq_lt hd
    hc hL j (ε := ε * (β * w ^ 2)) (by positivity)
  refine ⟨δ, hδ, fun γ M x₀ n r hγ hγδ hM hR hn hρ ht ↦ ?_⟩
  obtain ⟨hint, hlt⟩ := h γ M (r + 2) n hγ hγδ hM hR (by omega) hρ (by
    push_cast; rwa [show (r : ℝ) + 2 - n - 2 = r - n by ring])
  rw [add_sub_cancel_right] at hint hlt
  have hn' : n ≤ r := by omega
  have hcard : (0 : ℝ) < (cellFin d n r).card := Nat.cast_pos.2 (card_cellFin_pos d hn')
  let D (y : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ := MatrixChaos.frobNorm
    (energyTensor M (r + 2) (cube (latticePt n y) n) ω - energyTensor M (r + 2)
      (cube (latticePt n (SecondOrder.soCentre n (n + j + 2) y)) (n + j)) ω)
  have htile {y : Fin d → ℤ} (hy : y ∈ cellIndex d n r) :
      ∃ c ∈ cellIndex d (n + j) r,
        latticePt n (SecondOrder.soCentre n (n + j + 2) y) = latticePt (n + j) c := by
    obtain ⟨c, hc, a, ha, rfl⟩ := exists_fine (k := n + j) (by omega) hn hy
    exact ⟨c, hc, latticePt_soCentre_fine (by omega) c ha⟩
  have hfrob : Continuous fun Y : Mat d ↦ MatrixChaos.frobNorm Y := by
    simpa only [Real.rpow_one] using MatrixChaos.continuous_frobNorm_rpow (d := d) zero_le_one
  have hD {y : Fin d → ℤ} (hy : y ∈ cellIndex d n r) : Measurable (D y) := by
    obtain ⟨c, hc, hyc⟩ := htile hy
    simp only [D, hyc]
    exact hfrob.measurable.comp (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      ((measurable_cell M hn' hy).eval.eval).sub ((measurable_cell M hn hc).eval.eval))
  let A (ω : ℤ → ShellField d) : ℝ := (∑ y ∈ cellFin d n r, D y ω ^ 2) / (cellFin d n r).card
  have hA : Measurable A := (Finset.measurable_sum _ fun y hy ↦
    (hD (mem_cellFin.1 hy)).pow_const 2).div_const _
  have hAeq (ω : ℤ → ShellField d) := cellAvg_eq_sum n r fun y ↦ D y ω ^ 2
  have hA0 (ω : ℤ → ShellField d) : 0 ≤ A ω := by positivity
  have e : (fun ω ↦ cellAvg (cellIndex d n r) fun y ↦ D y ω ^ 2) = A := funext hAeq
  change Integrable (fun ω ↦ cellAvg (cellIndex d n r) fun y ↦ D y ω ^ 2) _ at hint
  change ∫ ω, cellAvg (cellIndex d n r) (fun y ↦ D y ω ^ 2) ∂_ < _ at hlt
  rw [e] at hint
  simp only [hAeq] at hlt
  have hb : 0 < β * w ^ 2 := by positivity
  have hm := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hA0) hint (β * w ^ 2)
  have key : M.P.toMeasure {ω | β * w ^ 2 ≤ A ω} ≤ ENNReal.ofReal ε := by
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le]
    have := hm.trans hlt.le
    rw [mul_comm] at this
    exact le_of_mul_le_mul_right this hb
  rw [← measure_envPull_preimage M hR x₀ (measurableSet_le measurable_const hA)] at key
  refine (measure_mono fun ω (hω : _ < _) ↦ ?_).trans key
  have hsum : (((cellFin d n r).filter fun y ↦ w < D y (envPull 1 x₀ ω)).card : ℝ) * w ^ 2 ≤
      ∑ y ∈ cellFin d n r, D y (envPull 1 x₀ ω) ^ 2 := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ _ _ fun y hy ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
    exact pow_le_pow_left₀ hw.le (Finset.mem_filter.1 hy).2.le 2
  have hcongr : ((cellFin d n r).filter fun y ↦ w < D y (envPull 1 x₀ ω)) =
      (cellFin d n r).filter fun y ↦ w < MatrixChaos.frobNorm
          (windowEnergyTensor M x₀ (r + 2) (cube (x₀ + latticePt n y) n) ω -
            windowEnergyTensor M x₀ (r + 2) (cube (x₀ + latticePt n
              (SecondOrder.soCentre n (n + j + 2) y)) (n + j)) ω) := by
    refine Finset.filter_congr fun y hy ↦ ?_
    obtain ⟨c, hc, hyc⟩ := htile (mem_cellFin.1 hy)
    rw [window_cell_eq M x₀ hn' (mem_cellFin.1 hy) ω, hyc, window_cell_eq M x₀ hn hc ω]
    simp only [D, hyc]
  rw [← hcongr] at hω
  change β * w ^ 2 ≤ A (envPull 1 x₀ ω)
  rw [le_div_iff₀ hcard]
  refine le_trans ?_ hsum
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hω.le (sq_nonneg w)

end ScalarMultifractal.Thin.Block
