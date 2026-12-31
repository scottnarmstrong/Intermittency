module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.energyTensor
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.WeightedRecursion.Defs
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Joining.Main.Limit
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Translated.Polar
import Mathlib.MeasureTheory.Integral.MeanInequalities
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Dimension.Upper.Average
import ScalarMultifractal.Dimension.Upper.Mean
import ScalarMultifractal.Dimension.Upper.ZeroViscosity
import ScalarMultifractal.Pressure.Energy.Average
import ScalarMultifractal.WeightedRecursion.Main
import ScalarMultifractal.WeightedRecursion.Parameters

/-! # Lemma 5.7 of *The multifractal structure*: the block fractional moment

Source: `sections/05-dimension.tex:267-285`. The conclusion of Lemma 5.7 is derived from the weighted recursion
(Lemma 5.4) and from the bound for the expected volume of the exceptional leaves (Lemma 5.6): the good leaves contribute
the first term of (e.dm.frac.nu), and Hölder's inequality on the product of the environment and the uniform leaf gives
the second one. The case `ν = 0` follows by the passage `ν → 0` at a fixed depth. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.WeightedRecursion
open ScalarMultifractal.Pressure.Energy
open scoped ENNReal NNReal

namespace ScalarMultifractal.Dimension.Upper

variable {d : ℕ}

/-- The average over the cells of `I₀` of the densities `tr 𝕐_P` is `tr 𝕐_{I₀}`, for `I₀ ⊆ D`. -/
private theorem cellAvg_trace_energyTensor (M : ABKModel d) (ω : ℤ → ShellField d) {c : Vec d} {n k : ℤ} (hnk : n ≤ k)
    (hc : cube c k ⊆ cube 0 0) : (cellAvg (cellIndex d n k) fun y ↦
      Matrix.trace (energyTensor M 0 (cube (c + latticePt n y) n) ω)) = Matrix.trace (energyTensor M 0 (cube c k) ω) := by
  obtain ⟨f, -, hint, hY⟩ := exists_energyDensity M ω
  rw [hY _ hc, volumeAverage_cube_eq_cellAvg hnk c (hint.mono_set hc)]
  exact congrArg (cellAvg _) (funext fun y ↦ hY _ (((cube_cellPartition hnk c).2.1 y.1 y.2).trans hc))

open Classical in
/-- **Good and exceptional leaves of one realization**: with the bound `A y^q` for the good leaves, the average of
`y_P^q` is at most `A y^q + v^{1-q} y^q`, where `v` is the fraction of the exceptional leaves and `y = tr 𝕐_{I₀}`. -/
private theorem ofReal_cellAvg_rpow_le (M : ABKModel d) (ω : ℤ → ShellField d) {n k : ℤ} (hnk : n ≤ k) (z : Fin d → ℤ)
    (hc : cube (latticePt k z) k ⊆ cube 0 0) {q A : ℝ} (hq : 0 < q) (hq1 : q < 1) (hA : 0 ≤ A) (G : Vec d → Prop)
    (hG : (cellAvg (cellIndex d n k) fun y ↦ if G (latticePt k z + latticePt n y) then
        Matrix.trace (energyTensor M 0 (cube (latticePt k z + latticePt n y) n) ω) ^ q else 0) ≤
      A * Matrix.trace (energyTensor M 0 (cube (latticePt k z) k) ω) ^ q) :
    ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦
        Matrix.trace (energyTensor M 0 (cube (latticePt k z + latticePt n y) n) ω) ^ q) ≤
      ENNReal.ofReal A * ENNReal.ofReal (Matrix.trace (energyTensor M 0 (cube (latticePt k z) k) ω)) ^ q +
        ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦ if G (latticePt k z + latticePt n y) then 0 else 1) ^ (1 - q) *
          ENNReal.ofReal (Matrix.trace (energyTensor M 0 (cube (latticePt k z) k) ω)) ^ q := by
  let y (w : Fin d → ℤ) : ℝ := Matrix.trace (energyTensor M 0 (cube (latticePt k z + latticePt n w) n) ω)
  have hy (Q : Set (Vec d)) : 0 ≤ Matrix.trace (energyTensor M 0 Q ω) :=
    Local.trace_windowEnergyTensor_nonneg M 0 0 Q ω
  have hy' (w) : 0 ≤ y w := hy _
  have hq1' : 0 < 1 - q := sub_pos.2 hq1
  let S := (finite_cellIndex d n k).toFinset
  have hcard : (cubeCells z k n hnk).card = S.card := by
    rw [Finset.card_eq_sum_ones, Cells.sum_cubeCells, ← Finset.card_eq_sum_ones]
  -- the split into good and exceptional leaves
  have hsplit (w : Fin d → ℤ) : ENNReal.ofReal (y w ^ q) =
      ENNReal.ofReal (if G (latticePt k z + latticePt n w) then y w ^ q else 0) +
        ENNReal.ofReal (if G (latticePt k z + latticePt n w) then 0 else 1) ^ (1 - q) * ENNReal.ofReal (y w) ^ q := by
    by_cases h : G (latticePt k z + latticePt n w)
    · simp [h, ENNReal.zero_rpow_of_pos hq1']
    · simp [h, ENNReal.ofReal_rpow_of_nonneg (hy' w) hq.le]
  have h1 := ENNReal.ofReal_le_ofReal hG
  rw [ENNReal.ofReal_mul hA, ← ENNReal.ofReal_rpow_of_nonneg (hy _) hq.le] at h1
  have h2 := average_rpow_mul_rpow_le S
    (fun w ↦ ENNReal.ofReal (if G (latticePt k z + latticePt n w) then 0 else 1)) (fun w ↦ ENNReal.ofReal (y w))
    hq1'.le hq.le (sub_add_cancel 1 q)
  rw [← hcard, ← ofReal_cellAvg_eq_sum_div z hnk fun w ↦ by split_ifs <;> norm_num,
    ← ofReal_cellAvg_eq_sum_div z hnk hy', cellAvg_trace_energyTensor M ω hnk hc] at h2
  rw [ofReal_cellAvg_eq_sum_div z hnk (g := fun w ↦ y w ^ q) fun w ↦ Real.rpow_nonneg (hy' w) q,
    Finset.sum_congr rfl fun w _ ↦ hsplit w, Finset.sum_add_distrib, ENNReal.add_div]
  refine add_le_add (le_trans (le_of_eq ?_) h1) h2
  exact (ofReal_cellAvg_eq_sum_div z hnk (g := fun w ↦ if G (latticePt k z + latticePt n w) then y w ^ q else 0)
    fun w ↦ by split_ifs; exacts [Real.rpow_nonneg (hy' w) q, le_rfl]).symm

/-- **Hölder's inequality on the joint space**: for a probability measure, `𝔼 (A Y^q + V^{1-q} Y^q)` is at most
`(A + (𝔼 V)^{1-q}) (𝔼 Y)^q`. -/
private theorem lintegral_split_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V Y : Ω → ℝ≥0∞} (hV : AEMeasurable V P) (hY : AEMeasurable Y P) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {A : ℝ≥0∞}
    (hA : A ≠ ⊤) : ∫⁻ ω, (A * Y ω ^ q + V ω ^ (1 - q) * Y ω ^ q) ∂P ≤
      (A + (∫⁻ ω, V ω ∂P) ^ (1 - q)) * (∫⁻ ω, Y ω ∂P) ^ q := by
  have hq1' : 0 ≤ 1 - q := (sub_pos.2 hq1).le
  rw [lintegral_add_left' ((hY.pow_const q).const_mul A), lintegral_const_mul' _ _ hA, add_mul]
  gcongr
  · have := ENNReal.lintegral_mul_norm_pow_le (μ := P) (f := fun _ ↦ 1) aemeasurable_const hY hq1' hq.le (sub_add_cancel 1 q)
    simpa using this
  · exact ENNReal.lintegral_mul_norm_pow_le hV hY hq1' hq.le (sub_add_cancel 1 q)

open Classical in
/-- **Lemma 5.7 of *The multifractal structure* (block fractional moment)** from Lemma 5.6. The hypothesis is the
bound of Lemma 5.6 for the fraction of the exceptional leaves, `𝔼 v ≤ 16 e^{-2ΛK}`, with a measurable majorant `V` of
`v`. It is asked for every `Λ ≥ 1`, every `b` and every `ε₂ > 0`, so without the conditions on `b` and `ε₂` in
(P2)-(P4). -/
theorem block_fractional_moment_of_exceptionalLeaves (d : ℕ) (hd : 2 ≤ d)
    (hbad : ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 → ∀ κ : ℝ, 2 / 3 < κ ∧ κ < 1 →
      ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ Λ : ℝ, 1 ≤ Λ → ∀ b : ℕ, ∀ ε₂ : ℝ, 0 < ε₂ →
      ∃ γ1 : ℝ, 0 < γ1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      let Mdep : ℕ := ⌊Λ / (γ * Real.log 3)⌋₊
      ∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 → ∀ K : ℕ, 10 ≤ K →
      let N : ℤ := n0 + K * (Mdep + b + 2 : ℕ)
      molecularRatio M.nu γ cstar (2 - N) ≤ 1 / blockLength κ γ →
      ∃ V : (ℤ → ShellField d) → ℝ≥0∞, AEMeasurable V M.P.toMeasure ∧
        ∫⁻ ω, V ω ∂M.P.toMeasure ≤ ENNReal.ofReal (16 * Real.exp (-(2 * Λ * K))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (cellAvg (cellIndex d (-N) (-n0)) fun y ↦
          if IsGoodLeaf M γ q Λ ε₂ (ε / 10) b Mdep n0 z K (latticePt (-n0) z + latticePt (-N) y) ω then 0 else 1) ≤ V ω) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ kstar : ℕ, 4 ≤ kstar ∧
    ∀ cstar : ℝ, (0 < cstar ∧ cstar ≤ 3 / 2) →
    ∃ Ccmp : ℝ, 1 ≤ Ccmp ∧
    ∀ κ : ℝ, (2 / 3 < κ ∧ κ < 1) →
    ∃ C : ℝ, 0 < C ∧
    ∀ q : ℝ, ∀ hq : 0 < q, q < 1 → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ Λ : ℝ, 1 ≤ Λ ∧
      Real.log (2 * (6 * 3 ^ d * Ccmp * (2 * d))) ≤ ε / 10 * (2 * Λ / (d + 2) * q * (1 - q)) ∧
    ∃ b : ℕ, kstar + 4 ≤ b ∧
      (3 : ℝ) ^ (-((b : ℝ) * q / 2)) ≤ Real.exp (-(2 * Λ / (d + 2) * q * (1 - q))) ∧
      (∀ b' : ℕ, kstar + 4 ≤ b' → b' < b →
        Real.exp (-(2 * Λ / (d + 2) * q * (1 - q))) < (3 : ℝ) ^ (-((b' : ℝ) * q / 2))) ∧
    ∃ γ1 : ℝ, 0 < γ1 ∧ γ1 ≤ 1 / 256 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
      let h : ℝ := blockLength κ γ
      let Mdep : ℕ := ⌊Λ / (γ * Real.log 3)⌋₊
      let Mb : ℕ := Mdep + b + 2
      let ϖ : ℝ := 2 * Λ / (d + 2) * q * (1 - q)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 →
      let bound : ℕ → ℝ := fun K ↦
        (C / (volume (cube (latticePt (-n0) z) (-n0))).toReal) ^ q *
          (2 * Real.exp (-((1 - ε / 5) * ϖ * ((K : ℝ) - 2))) +
            16 * Real.exp (-(2 * (1 - q) * Λ * K)))
      (∀ K : ℕ, 10 ≤ K → molecularRatio M.nu γ cstar (2 - (n0 + K * Mb)) ≤ 1 / h →
        let F : (ℤ → ShellField d) → ℝ := fun ω ↦
          cellAvg (cellIndex d (-(n0 + K * Mb)) (-n0)) fun y ↦
            Matrix.trace (energyTensor M 0 (cube (latticePt (-n0) z +
              latticePt (-(n0 + K * Mb)) y) (-(n0 + K * Mb))) ω) ^ q
        AEMeasurable F M.P.toMeasure ∧
          ∫⁻ ω, ENNReal.ofReal (F ω) ∂M.P.toMeasure ≤ ENNReal.ofReal (bound K)) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        let F0 : (k : ℕ) → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦
          cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z (-n0)
            (-(n0 + k)) (by omega)
        (∀ k : ℕ, AEMeasurable (F0 k) M.P.toMeasure ∧ ∫⁻ ω, F0 k ω ∂M.P.toMeasure < ⊤) ∧
        (∀ K : ℕ, 10 ≤ K →
          ∫⁻ ω, F0 (K * Mb) ω ∂M.P.toMeasure ≤ ENNReal.ofReal (bound K)) ∧
        ∀ k k' : ℕ, k ≤ k' →
          ∫⁻ ω, F0 k' ω ∂M.P.toMeasure ≤ ∫⁻ ω, F0 k ω ∂M.P.toMeasure := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨k, εs, C', Cch, hk, hεs, -, -, Hrec⟩ := weighted_recursion d hd
  refine ⟨k, hk, fun cstar hcstar ↦ ?_⟩
  obtain ⟨Ccmp, γa, hCcmp, hγa, Hrec⟩ := Hrec cstar hcstar
  refine ⟨Ccmp, hCcmp, fun κ hκ ↦ ?_⟩
  obtain ⟨C, hC, γb, hγb, Hmean⟩ := exists_lintegral_trace_energyTensor_le d hd cstar hcstar κ hκ
  obtain ⟨γc, hγc, Hfin⟩ := exists_lintegral_cellDensityAvg_trace_le d hd cstar hcstar
  obtain ⟨γd, hγd, Hmono⟩ := exists_lintegral_cellDensityAvg_trace_le_of_le d hd cstar hcstar
  obtain ⟨γe, hγe, Hzero⟩ := exists_lintegral_cellDensityAvg_trace_le_of_eventually d hd cstar hcstar
  obtain ⟨γf, hγf, -, Hlen⟩ := exconv_blockLength_threshold hκ.1 1 (c := 1) one_pos
  refine ⟨C, hC, fun q hq hq1 ε hε hε4 ↦ ?_⟩
  obtain ⟨Λ, hΛ, hP2, b, hb, hP3, hb', ε₂, hε₂, hexc, hP4⟩ :=
    exists_parameters (d := d) k C' Cch Ccmp hεs.1 (q := q) (ε := ε) ⟨hq, hq1⟩ hε
  obtain ⟨γg, hγg, Hbad⟩ := hbad cstar hcstar κ hκ q ⟨hq, hq1⟩ ε ⟨hε, hε4⟩ Λ hΛ b ε₂ hε₂.1
  obtain ⟨γ1, hγ1, hγ1', hγ256, -, Hγ⟩ := exists_gamma_threshold (d := d) (by omega) hq hε hΛ b
    (γ' := min (min γa (min γb γc)) (min (min γd γe) (min γf γg))) (lt_min (lt_min hγa.1 (lt_min hγb hγc))
      (lt_min (lt_min hγd hγe) (lt_min hγf hγg))) 0 one_pos one_pos 0 0 0
  refine ⟨Λ, hΛ, hP2, b, hb, hP3, hb', γ1, hγ1, hγ256, fun γ hγ hle ↦ ?_⟩
  obtain ⟨⟨hle₁, hle₂, hle₃⟩, ⟨hle₄, hle₅⟩, hle₆, hle₇⟩ :
      (γ ≤ γa ∧ γ ≤ γb ∧ γ ≤ γc) ∧ (γ ≤ γd ∧ γ ≤ γe) ∧ γ ≤ γf ∧ γ ≤ γg := by
    simpa only [le_min_iff] using hle.trans hγ1'
  obtain ⟨-, hsmall, hMdep, -⟩ := Hγ γ ⟨hγ, hle⟩
  intro h Mdep Mb ϖ M hM hrot n0 z hI0 bound
  have hroot := subset_closure.trans hI0
  -- the case `ν > 0`, for every model with these data
  have Hν (M : ABKModel d) (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M) (K : ℕ) (hK : 10 ≤ K)
      (hmol : molecularRatio M.nu γ cstar (2 - (n0 + K * Mb)) ≤ 1 / h) :
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(n0 + K * Mb)) (-n0)) fun y ↦
        Matrix.trace (energyTensor M 0 (cube (latticePt (-n0) z + latticePt (-(n0 + K * Mb)) y) (-(n0 + K * Mb))) ω) ^ q)
        ∂M.P.toMeasure ≤ ENNReal.ofReal (bound K) := by
    obtain ⟨V, hV, hVle, hVae⟩ := Hbad γ hγ hle₇ M hM hrot n0 z hI0 K hK hmol
    have hn : -(n0 + K * (Mb : ℤ)) ≤ -n0 := by
      have : 0 ≤ (K : ℤ) * Mb := by positivity
      omega
    let Y (ω : ℤ → ShellField d) : ℝ≥0∞ := ENNReal.ofReal (Matrix.trace (energyTensor M 0 (cube (latticePt (-n0) z) (-n0)) ω))
    have hY : Measurable Y := (Finset.measurable_fun_sum _ fun a _ ↦
      gncells_measurable_energyTensor M 0 (-n0) _ hroot a a).ennreal_ofReal
    set A : ℝ := 2 * Real.exp (-((1 - ε / 5) * ϖ * ((K : ℝ) - 2)))
    have hK2 : ((K - 2 : ℕ) : ℝ) = (K : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hrate : 2 * (2 * recursionRate d Ccmp Λ q ^ (1 - ε / 10)) ^ (K - 2) ≤ A := by
      have h1 := (recursionRate_bounds (d := d) (by omega) hCcmp (by linarith) ⟨hq, hq1⟩ ⟨hε, hε4⟩ hP2).2
      have h0 : 0 ≤ recursionRate d Ccmp Λ q := by
        rw [recursionRate]
        positivity
      refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) h1 _).trans_eq ?_) zero_le_two
      rw [← Real.exp_nat_mul, hK2]
      congr 1
      change _ * -((1 - ε / 5) * ϖ) = _
      ring
    have hpt : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (cellAvg (cellIndex d (-(n0 + K * Mb)) (-n0)) fun y ↦
        Matrix.trace (energyTensor M 0 (cube (latticePt (-n0) z + latticePt (-(n0 + K * Mb)) y) (-(n0 + K * Mb))) ω) ^ q) ≤
          ENNReal.ofReal A * Y ω ^ q + V ω ^ (1 - q) * Y ω ^ q := by
      filter_upwards [hVae] with ω hω
      have hrec := (Hrec q ⟨hq, hq1⟩ ε ⟨hε, hε4⟩ Λ hΛ hP2 b hb hP3 ε₂ hε₂ hexc hP4 γ M hM hle₁ hsmall Mdep hMdep n0 z
        hI0 K (by omega) ω).2.2
      refine (ofReal_cellAvg_rpow_le M ω hn z hroot hq hq1 (A := A) (by positivity)
        (fun x ↦ IsGoodLeaf M γ q Λ ε₂ (ε / 10) b Mdep n0 z K x ω) (hrec.trans ?_)).trans ?_
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hrate
          (Real.rpow_nonneg (Local.trace_windowEnergyTensor_nonneg M 0 0 _ ω) q)
      · gcongr
    have hC0 : 0 ≤ C / (volume (cube (latticePt (-n0) z) (-n0))).toReal := div_nonneg hC.le ENNReal.toReal_nonneg
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal A * Y ω ^ q + V ω ^ (1 - q) * Y ω ^ q) ∂M.P.toMeasure := lintegral_mono_ae hpt
      _ ≤ (ENNReal.ofReal A + (∫⁻ ω, V ω ∂M.P.toMeasure) ^ (1 - q)) * (∫⁻ ω, Y ω ∂M.P.toMeasure) ^ q :=
        lintegral_split_le hV hY.aemeasurable hq hq1 ENNReal.ofReal_ne_top
      _ ≤ (ENNReal.ofReal A + ENNReal.ofReal (16 * Real.exp (-(2 * Λ * K))) ^ (1 - q)) *
          ENNReal.ofReal (C / (volume (cube (latticePt (-n0) z) (-n0))).toReal) ^ q := by
        gcongr
        exact Hmean γ hγ hle₂ M hM hrot _ _ hroot
      _ ≤ (ENNReal.ofReal A + ENNReal.ofReal (16 * Real.exp (-(2 * (1 - q) * Λ * K)))) *
          ENNReal.ofReal (C / (volume (cube (latticePt (-n0) z) (-n0))).toReal) ^ q := by
        gcongr
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_pos.2 hq1).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
        have h16 : (16 : ℝ) ^ (1 - q) ≤ 16 := Real.rpow_le_self_of_one_le (by norm_num) (by linarith)
        rw [show -(2 * Λ * K) * (1 - q) = -(2 * (1 - q) * Λ * K) by ring]
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_rpow_of_nonneg hC0 hq.le,
          ← ENNReal.ofReal_mul (by positivity), mul_comm]
  refine ⟨fun K hK hmol ↦ ⟨?_, Hν M hM hrot K hK hmol⟩, fun μ hμ ↦ ⟨fun k ↦ ⟨?_, ?_⟩, fun K hK ↦ ?_, fun k k' hkk ↦ ?_⟩⟩
  · refine gndesc_aemeasurable_cellAvg (finite_cellIndex d _ _) fun y ↦ ?_
    have hn : -(n0 + K * (Mb : ℤ)) ≤ -n0 := by
      have : 0 ≤ (K : ℤ) * Mb := by positivity
      omega
    exact ((Finset.measurable_fun_sum _ fun a _ ↦ gncells_measurable_energyTensor M 0 _ _
      (((cube_cellPartition hn (latticePt (-n0) z)).2.1 y.1 y.2).trans hroot) a a).pow_const q).aemeasurable
  · exact (measurable_cellDensityAvg_trace hμ.2.1 hq z _ _ (by omega)).aemeasurable
  · obtain ⟨B, hB, HB⟩ := Hfin γ hγ hle₃ q hq
    exact (HB M hM hrot μ hμ z _ _ (by omega) hroot).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB)
  · have hlen : 0 < 1 / h := one_div_pos.2 (one_pos.trans_le (Hlen γ hγ hle₆).1)
    refine Hzero γ hγ hle₅ M hM hrot μ hμ q hq hq1.le z _ _ (by omega) hroot _ ?_
    filter_upwards [exjmain_eventually_molecular γ cstar (2 - (n0 + K * Mb)) hlen] with ν hν
    have := Hν { M with nu := ν.1, nu_pos := ν.2 } hM hrot K hK hν
    rw [Nat.cast_mul]
    exact this
  · exact Hmono γ hγ hle₄ M hM hrot μ hμ q hq hq1.le z (-n0) _ _ (by omega) (by omega)

end ScalarMultifractal.Dimension.Upper
