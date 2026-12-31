module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.height
public import ScalarMultifractal.Typical.Height.Inviscid
public import ScalarMultifractal.Typical.Height.SampledLaw
public import ScalarMultifractal.Typical.Height.Trace
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Genealogy.Split.Main.Scales
import ScalarMultifractal.Typical.Height.Gradient
import ScalarMultifractal.Typical.Height.Limits

/-! # Energy-sampled cells at every height (Proposition 10.8)

Source: `sections/10b-heights.tex:51-87`. -/

public section

open MeasureTheory Filter Topology InformationTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Typical.Height

variable {d : ℕ}

/-- The mean of an almost surely nonnegative function with a finite integral in `ℝ≥0∞`. -/
private theorem integrable_ofReal_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℝ} (hF : Measurable F)
    (h0 : 0 ≤ᵐ[P] F) (ht : ∫⁻ ω, ENNReal.ofReal (F ω) ∂P ≠ ⊤) :
    Integrable F P ∧ 0 ≤ ∫ ω, F ω ∂P ∧ ∫⁻ ω, ENNReal.ofReal (F ω) ∂P = ENNReal.ofReal (∫ ω, F ω ∂P) := by
  have hi := (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable h0).1 ht
  exact ⟨hi, integral_nonneg_of_ae h0, (ofReal_integral_eq_lintegral_ofReal hi h0).symm⟩

private theorem cellDensity_smul (s : Option {ξ : Vec d // vecNorm ξ = 1}) (a : ℝ) (A : Mat d) :
    cellDensity s (a • A) = a * cellDensity s A := by
  cases s with
  | none =>
    simp only [cellDensity, Matrix.trace_smul, smul_eq_mul]
    ring
  | some ξ =>
    simp only [cellDensity, vecDot, matVecMul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- From the cell-average bounds in `ℝ≥0∞` to means. -/
private theorem mean_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {I : Set (Fin d → ℤ)} (hI : I.Finite)
    {Y : I → Ω → ℝ} (hY : ∀ y, Measurable (Y y)) (h0 : ∀ᵐ ω ∂P, ∀ y, 0 ≤ Y y ω) {c C₁ C₂ C H h : ℝ} (hH : 0 ≤ H)
    (hh : 1 ≤ h) (hC₂ : 0 ≤ C₂) (h1 : C₁ ≤ C) (h2 : C₂ ≤ C)
    (hm : ∀ q : ℝ, 3 / 4 ≤ q → q ≤ 5 / 4 → (∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ Y y ω ^ q) ∂P) ∈
      Set.Icc (ENNReal.ofReal (Real.exp (c * (q * (q - 1)) * H - C₁ * (1 + H / h))))
        (ENNReal.ofReal (Real.exp (c * (q * (q - 1)) * H + C₁ * (1 + H / h)))))
    (hl : ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ Y y ω * |Real.log (Y y ω) - c * H|) ∂P ≤
      ENNReal.ofReal (C₂ * (1 + Real.sqrt H + H / Real.sqrt h)) * ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ Y y ω) ∂P) :
    (∀ q : ℝ, 3 / 4 ≤ q → q ≤ 5 / 4 →
      Integrable (fun ω ↦ cellAvg I fun y ↦ Y y ω ^ q) P ∧ 0 < ∫ ω, cellAvg I (fun y ↦ Y y ω ^ q) ∂P ∧
        |Real.log (∫ ω, cellAvg I (fun y ↦ Y y ω ^ q) ∂P) - c * (q * (q - 1)) * H| ≤ C * (1 + H / h)) ∧
      Integrable (fun ω ↦ cellAvg I fun y ↦ Y y ω * |Real.log (Y y ω) - c * H|) P ∧
        (∫ ω, cellAvg I (fun y ↦ Y y ω * |Real.log (Y y ω) - c * H|) ∂P) / (∫ ω, cellAvg I (fun y ↦ Y y ω) ∂P) ≤
          C * (1 + Real.sqrt H + H / Real.sqrt h) := by
  have hfin := hI.fintype
  have avg0 {f : I → Ω → ℝ} (hf : ∀ᵐ ω ∂P, ∀ y, 0 ≤ f y ω) : 0 ≤ᵐ[P] fun ω ↦ cellAvg I fun y ↦ f y ω :=
    hf.mono fun ω hω ↦ by
      simp only [Pi.zero_apply, cellAvg, finsum_eq_sum_of_fintype]
      exact div_nonneg (Finset.sum_nonneg fun y _ ↦ hω y) (Nat.cast_nonneg _)
  have hHh : 0 ≤ H / h := by positivity
  have hmom (q : ℝ) (hq : 3 / 4 ≤ q) (hq' : q ≤ 5 / 4) :
      Integrable (fun ω ↦ cellAvg I fun y ↦ Y y ω ^ q) P ∧ 0 < ∫ ω, cellAvg I (fun y ↦ Y y ω ^ q) ∂P ∧
        |Real.log (∫ ω, cellAvg I (fun y ↦ Y y ω ^ q) ∂P) - c * (q * (q - 1)) * H| ≤ C * (1 + H / h) := by
    obtain ⟨hlo, hup⟩ := hm q hq hq'
    obtain ⟨hi, hn, he⟩ := integrable_ofReal_integral (measurable_cellAvg hI fun y ↦ (hY y).pow_const q)
      (avg0 (h0.mono fun ω hω y ↦ Real.rpow_nonneg (hω y) q)) (hup.trans_lt ENNReal.ofReal_lt_top).ne
    rw [he] at hlo hup
    have hlo := (ENNReal.ofReal_le_ofReal_iff hn).1 hlo
    have hup := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 hup
    have hpos := (Real.exp_pos _).trans_le hlo
    refine ⟨hi, hpos, abs_le.2 ⟨?_, ?_⟩⟩
    · linarith [(Real.le_log_iff_exp_le hpos).2 hlo, mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + H / h)]
    · linarith [(Real.log_le_iff_le_exp hpos).2 hup, mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + H / h)]
  refine ⟨hmom, ?_⟩
  obtain ⟨hi1, hpos1, -⟩ := hmom 1 (by norm_num) (by norm_num)
  simp only [Real.rpow_one] at hi1 hpos1
  have he1 := (ofReal_integral_eq_lintegral_ofReal hi1 (avg0 h0)).symm
  rw [he1] at hl
  obtain ⟨hi, hn, he⟩ := integrable_ofReal_integral
    (measurable_cellAvg hI (f := fun y ω ↦ Y y ω * |Real.log (Y y ω) - c * H|) fun y ↦ (hY y).mul
      (continuous_abs.measurable.comp ((Real.measurable_log.comp (hY y)).sub_const _)))
    (avg0 (h0.mono fun ω hω y ↦ mul_nonneg (hω y) (abs_nonneg _)))
    (hl.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  refine ⟨hi, ?_⟩
  have hb : 0 ≤ 1 + Real.sqrt H + H / Real.sqrt h := by positivity
  rw [he, ← ENNReal.ofReal_mul' hpos1.le] at hl
  have h3 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC₂ hb) hpos1.le)).1 hl
  rw [div_le_iff₀ hpos1]
  exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hb) hpos1.le)

/-- **Energy-sampled cells at every height** (Proposition 10.8). The data are `d ≥ 2`, `c⋆` and `κ`; `C` and `γ₂` depend only
on them. (The source also asks for `γ₂ ≤ γ_A`; `γ_A` is an existential constant of another statement, and `γ₂` can be decreased.)
`Y` is the energy density of a cell and `c_d = 2/(d + 2)`. The parameter `s` is the choice of the energy: a fixed unit vector
`ξ`, or `none` for the trace divided by `d`. The mean `E` over the shells and an independent uniform cell is `∫ cellAvg · ∂ℙ`.

* **Positive viscosity.** For every law, `γ ≤ γ₂`, `m ≥ n + 2` and `ν > 0` with `ϱ_{n+2} ≤ 1`, the cells have scale `n` in
  `□_{m-2}`, `Y` is `ν ⨍_Q |∇u_m[ξ]|²/σ̄_m(ν)` (`cellDensity_energyTensor_eq`) or `tr 𝕐_Q/d`, and `H = log (S_m/S_{n+2})`.
  For all `q ∈ [3/4, 5/4]`, `Y^q` has a finite positive mean and `|log E Y^q - c_d q (q - 1) H| ≤ C (1 + H/h)`; and
  `Y |log Y - c_d H|` is integrable with `E [Y |log Y - c_d H|]/E Y ≤ C (1 + √H + H/√h)`.
* **Zero viscosity.** The same at `ν = 0`, `m = 0`, `n = -N`, `N ≥ 2`, for `Y = μ(Q)/|Q|`, `μ = μ_ξ` or `τ/d`, and
  `H = (N - 2) γ log 3`.
* **Joint limit.** Along every sequence of laws with the same data, `γ → 0` and `H → ∞` at `ν = 0`, let `w` be the normalized
  cell masses. Then `w` is almost surely a probability with finite relative entropy, and the `w`-mean of `|H⁻¹ log Y - c_d|`
  tends to zero in probability and `D_KL(w ‖ U)/H → c_d` in probability, `U` the uniform law on the cells of `A_*`. The
  probabilities are outer measures, so no measurability is implicit.

Conventions. `Real.log 0 = 0`, so density-weighted functions of the logarithm vanish at zero density, as in the source; on zero
total mass `w` is the uniform cell law by the definition of `cellWeight`, and as then every density vanishes, the sampled log
density is zero. The densities are nonnegative (at `ν = 0` almost surely), which is part of the statement. -/
theorem energy_sampled_cells (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C γ₂ : ℝ, 0 < C ∧ 0 < γ₂ ∧
      -- positive viscosity
      (∀ γ : ℝ, 0 < γ → γ ≤ γ₂ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ s : Option {ξ : Vec d // vecNorm ξ = 1}, ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ 1 →
        let h : ℝ := blockLength κ γ
        let H : ℝ := height M.nu γ cstar m n
        let c : ℝ := 2 / ((d : ℝ) + 2)
        let I := cellIndex d n (m - 2)
        let Y : I → (ℤ → ShellField d) → ℝ := fun y ω ↦ cellDensity s (energyTensor M m (cube (latticePt n y) n) ω)
        (∀ y, Measurable (Y y)) ∧ (∀ y ω, 0 ≤ Y y ω) ∧
        (∀ q : ℝ, 3 / 4 ≤ q → q ≤ 5 / 4 →
          Integrable (fun ω ↦ cellAvg I fun y ↦ Y y ω ^ q) M.P.toMeasure ∧
          0 < ∫ ω, cellAvg I (fun y ↦ Y y ω ^ q) ∂M.P.toMeasure ∧
          |Real.log (∫ ω, cellAvg I (fun y ↦ Y y ω ^ q) ∂M.P.toMeasure) - c * (q * (q - 1)) * H| ≤ C * (1 + H / h)) ∧
        Integrable (fun ω ↦ cellAvg I fun y ↦ Y y ω * |Real.log (Y y ω) - c * H|) M.P.toMeasure ∧
        (∫ ω, cellAvg I (fun y ↦ Y y ω * |Real.log (Y y ω) - c * H|) ∂M.P.toMeasure) /
            (∫ ω, cellAvg I (fun y ↦ Y y ω) ∂M.P.toMeasure) ≤ C * (1 + Real.sqrt H + H / Real.sqrt h)) ∧
      -- zero viscosity
      (∀ γ : ℝ, 0 < γ → γ ≤ γ₂ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ s : Option {ξ : Vec d // vecNorm ξ = 1}, ∀ N : ℕ, 2 ≤ N →
        let h : ℝ := blockLength κ γ
        let H : ℝ := ((N : ℝ) - 2) * γ * Real.log 3
        let c : ℝ := 2 / ((d : ℝ) + 2)
        let I := cellIndex d (-(N : ℤ)) (-2)
        let Y : I → (ℤ → ShellField d) → ℝ := fun y ω ↦ cellDensity s (cellTensor μ (-(N : ℤ)) y ω)
        (∀ y, Measurable (Y y)) ∧ (∀ᵐ ω ∂M.P.toMeasure, ∀ y, 0 ≤ Y y ω) ∧
        (∀ q : ℝ, 3 / 4 ≤ q → q ≤ 5 / 4 →
          Integrable (fun ω ↦ cellAvg I fun y ↦ Y y ω ^ q) M.P.toMeasure ∧
          0 < ∫ ω, cellAvg I (fun y ↦ Y y ω ^ q) ∂M.P.toMeasure ∧
          |Real.log (∫ ω, cellAvg I (fun y ↦ Y y ω ^ q) ∂M.P.toMeasure) - c * (q * (q - 1)) * H| ≤ C * (1 + H / h)) ∧
        Integrable (fun ω ↦ cellAvg I fun y ↦ Y y ω * |Real.log (Y y ω) - c * H|) M.P.toMeasure ∧
        (∫ ω, cellAvg I (fun y ↦ Y y ω * |Real.log (Y y ω) - c * H|) ∂M.P.toMeasure) /
            (∫ ω, cellAvg I (fun y ↦ Y y ω) ∂M.P.toMeasure) ≤ C * (1 + Real.sqrt H + H / Real.sqrt h)) ∧
      -- the joint limit
      ∀ (γs : ℕ → ℝ) (Ms : ℕ → ABKModel d) (Ns : ℕ → ℕ) (μs : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)),
        (∀ n, 2 ≤ Ns n) → (∀ n, 0 < γs n) → (∀ n, IsShellModel (Ms n) (γs n) cstar) →
        (∀ n, IsRotationInvariant (Ms n)) → (∀ n, IsEnergyMeasure (Ms n) 0 (μs n)) → Tendsto γs atTop (𝓝 0) →
        let H : ℕ → ℝ := fun n ↦ ((Ns n : ℝ) - 2) * γs n * Real.log 3
        Tendsto H atTop atTop →
        ∀ s : Option {ξ : Vec d // vecNorm ξ = 1},
        let c : ℝ := 2 / ((d : ℝ) + 2)
        let I := fun n ↦ cellIndex d (-(Ns n : ℤ)) (-2)
        let Y := fun (n : ℕ) (ω : ℤ → ShellField d) (y : I n) ↦ cellDensity s (cellTensor (μs n) (-(Ns n : ℤ)) y ω)
        let w := fun (n : ℕ) (ω : ℤ → ShellField d) ↦
          cellWeight fun y : I n ↦ cellDensity s (μs n ω (cube (latticePt (-(Ns n : ℤ)) y) (-(Ns n : ℤ))))
        (∀ᶠ n in atTop, ∀ᵐ ω ∂(Ms n).P.toMeasure, IsProbabilityMeasure (cellLaw (w n ω)) ∧
          klDiv (cellLaw (w n ω)) (uniformCellLaw (I n)) ≠ ⊤) ∧
        ∀ η : ℝ, 0 < η →
          Tendsto (fun n ↦ (Ms n).P.toMeasure {ω | η ≤ ∑ᶠ y, w n ω y * |(H n)⁻¹ * Real.log (Y n ω y) - c|})
            atTop (𝓝 0) ∧
          Tendsto (fun n ↦ (Ms n).P.toMeasure {ω | η ≤
            |(klDiv (cellLaw (w n ω)) (uniformCellLaw (I n))).toReal / H n - c|}) atTop (𝓝 0) := by
  obtain ⟨C₁, γ₁, hC₁, hγ₁, H1⟩ := exists_viscous_moment d hd cstar hcstar κ hκ
  obtain ⟨C₂, γ₂, hC₂, hγ₂, H2⟩ := exists_viscous_log d hd cstar hcstar κ hκ
  obtain ⟨C₃, γ₃, hC₃, hγ₃, H3⟩ := exists_inviscid_moment d hd cstar hcstar κ hκ
  obtain ⟨C₄, γ₄, hC₄, hγ₄, H4⟩ := exists_inviscid_log d hd cstar hcstar κ hκ
  obtain ⟨γ₅, hγ₅, H5⟩ := exists_inviscid_measurable_nonneg d hd cstar hcstar
  obtain ⟨γ₆, hγ₆, -, H6⟩ := exists_threshold hκ.1 1 1 one_pos
  refine ⟨C₁ + C₂ + C₃ + C₄, min γ₁ (min γ₂ (min γ₃ (min γ₄ (min γ₅ γ₆)))), by positivity, by positivity,
    fun γ hγ hle M hM hrot s n m hnm hρ ↦ ?_, fun γ hγ hle M hM hrot μ hμ s N hN ↦ ?_, ?_⟩
  · simp only [le_min_iff] at hle
    intro h H c I Y
    have hm (y : I) : Measurable (Y y) :=
      measurable_cellDensity (fun ξ ↦ (measurable_nonneg_energyTensor M hnm y ξ).1) s
    have h0 (y : I) (ω : ℤ → ShellField d) : 0 ≤ Y y ω :=
      cellDensity_nonneg (fun ξ ↦ (measurable_nonneg_energyTensor M hnm y ξ).2 ω) s
    exact ⟨hm, h0, mean_bounds (finite_cellIndex d n (m - 2)) hm (.of_forall fun ω y ↦ h0 y ω)
      (gnsplit_height_nonneg hγ hcstar.1 (by omega)) (H6 γ hγ hle.2.2.2.2.2).1 hC₂.le (by linarith) (by linarith)
      (H1 γ hγ hle.1 M hM hrot s n m hnm hρ) (H2 γ hγ hle.2.1 M hM hrot s n m hnm hρ)⟩
  · simp only [le_min_iff] at hle
    intro h H c I Y
    obtain ⟨hm, h0⟩ := H5 γ hγ hle.2.2.2.2.1 M hM hrot μ hμ s
    have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := sub_nonneg.2 (by exact_mod_cast hN)
    have h0' : ∀ᵐ ω ∂M.P.toMeasure, ∀ y, 0 ≤ Y y ω := h0.mono fun ω hω y ↦ hω _ y
    exact ⟨fun y ↦ hm _ y, h0', mean_bounds (finite_cellIndex d (-(N : ℤ)) (-2)) (fun y ↦ hm _ y) h0' (by positivity)
      (H6 γ hγ hle.2.2.2.2.2).1 hC₄.le (by linarith) (by linarith) (H3 γ hγ hle.2.2.1 M hM hrot μ hμ s N hN)
      (H4 γ hγ hle.2.2.2.1 M hM hrot μ hμ s N hN)⟩
  · intro γs Ms Ns μs hN hγ hM hrot hμ h0 H hH s c I Y w
    have hw (n : ℕ) (ω : ℤ → ShellField d) : w n ω = cellWeight (Y n ω) := by
      have hv : (((3 : ℝ) ^ (-(Ns n : ℤ))) ^ d)⁻¹ ≠ 0 := by positivity
      refine (cellWeight_const_mul hv _).symm.trans (congrArg _ (funext fun y ↦ ?_))
      rw [← cellDensity_smul]
      simp only [Y, cellTensor, TwoLevel.chain_volume_cube]
    have hI (n : ℕ) : Nonempty (I n) := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d _ _⟩⟩
    simp only [hw]
    refine ⟨?_, tendsto_sampled_log_and_entropy d hd cstar hcstar κ hκ γs Ms Ns μs hN hγ hM hrot hμ h0 hH s⟩
    filter_upwards [h0.eventually_le_const hγ₅] with n hn
    have := (finite_cellIndex d (-(Ns n : ℤ)) (-2)).fintype
    refine (H5 _ (hγ n) hn (Ms n) (hM n) (hrot n) (μs n) (hμ n) s).2.mono fun ω hω ↦ ?_
    obtain ⟨h1, h2⟩ := cellWeight_nonneg_sum (m := Y n ω) fun y ↦ hω _ y
    exact ⟨⟨by rw [cellLaw_univ h1, h2, ENNReal.ofReal_one]⟩, klDiv_uniformCellLaw_ne_top _⟩

end ScalarMultifractal.Typical.Height
