module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
import AnomalousScaling.Model.Core.Facts
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Dimension.Upper.Average
import ScalarMultifractal.Dimension.Upper.Rate
import ScalarMultifractal.Dimension.Upper.ZeroViscosity
import Mathlib.MeasureTheory.Integral.MeanInequalities
import ScalarMultifractal.Frozen.traceMeasure_apply
public import ScalarMultifractal.Frozen.Defs.traceMeasure
import ScalarMultifractal.Pressure.Energy.Compare
import ScalarMultifractal.Pressure.Energy.Moment

/-! # Theorem 3.3(a) of *The multifractal structure*: the means at all depths and orders

Source: `sections/05-dimension.tex:287-298`. The bound (e.dm.frac.nu) of Lemma 5.7 at `ν = 0` and at the depths
`n₀ + K M_b` gives, with the monotonicity in the depth, the rate `α₁(1 - q)` at every depth, and Hölder's inequality
gives the rate `α₁(1 - q')` at the orders `q' ∈ [q, 1)`. The constants do not depend on the law. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Dimension.Upper

/-- The rate per block: `(1 - 2ε/5) γ M_b log 3 ≤ (1 - ε/5) q Λ` for `q ≥ 1 - ε/50`, if `γ(b + 2) log 3 ≤ ε/10`. -/
private theorem rate_per_block {ε q Λ γ : ℝ} {b : ℕ} (hε : 0 < ε) (hε4 : ε < 1 / 4) (hq : 1 - ε / 50 ≤ q)
    (hΛ : 1 ≤ Λ) (hγ : 0 < γ) (hb : γ * (b + 2) * Real.log 3 ≤ ε / 10) :
    (1 - 2 * ε / 5) * (γ * ((⌊Λ / (γ * Real.log 3)⌋₊ + b + 2 : ℕ) : ℝ) * Real.log 3) ≤ (1 - ε / 5) * q * Λ := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 := (le_div_iff₀ (mul_pos hγ hl)).1 (Nat.floor_le (div_nonneg (by linarith : 0 ≤ Λ) (mul_pos hγ hl).le))
  have h2 : γ * ((⌊Λ / (γ * Real.log 3)⌋₊ + b + 2 : ℕ) : ℝ) * Real.log 3 ≤ Λ + ε / 10 := by
    push_cast
    linarith
  have h3 : (1 - ε / 5) * (1 - ε / 50) * Λ ≤ (1 - ε / 5) * q * Λ := by
    have : 0 ≤ 1 - ε / 5 := by linarith
    gcongr
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - 2 * ε / 5)
  nlinarith [mul_le_mul_of_nonneg_left hΛ hε.le, mul_pos hε hε, mul_nonneg (mul_pos hε hε).le (by linarith : 0 ≤ Λ)]

/-- **Theorem 3.3(a), the means at the order `q = 1 - ε/(10(2d + 1))`**, from (e.dm.frac.nu) at `ν = 0`. -/
private theorem exists_moment_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {ε q : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) (hq : 0 < q) (hq1 : q < 1) (hqε : 1 - ε / 50 ≤ q)
    (hblock : ∃ C Λ : ℝ, ∃ b : ℕ, ∃ γ1 : ℝ, 0 < C ∧ 1 ≤ Λ ∧ 0 < γ1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ → ∀ K : ℕ, 10 ≤ K →
        ∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z (-n0)
          (-(n0 + (K * (⌊Λ / (γ * Real.log 3)⌋₊ + b + 2) : ℕ))) (by omega) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((C / (volume (cube (latticePt (-n0) z) (-n0))).toReal) ^ q *
          (2 * Real.exp (-((1 - ε / 5) * (2 * Λ / (d + 2) * q * (1 - q)) * ((K : ℝ) - 2))) +
            16 * Real.exp (-(2 * (1 - q) * Λ * K))))) :
    ∃ γ1 : ℝ, 0 < γ1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
      ∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 → ∃ C1 : ℝ, 0 < C1 ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ → ∀ k : ℕ,
          ∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z (-n0) (-(n0 + k)) (by omega)
            ∂M.P.toMeasure ≤
          ENNReal.ofReal (C1 * (3 : ℝ) ^ (-(2 * γ / (d + 2) * (1 - 2 * ε / 5) * (1 - q)) * ((n0 : ℝ) + k))) := by
  obtain ⟨C, Λ, b, γa, hC, hΛ, hγa, H⟩ := hblock
  obtain ⟨γb, hγb, Hmono⟩ := exists_lintegral_cellDensityAvg_trace_le_of_le d hd cstar hcstar
  obtain ⟨γc, hγc, Hfin⟩ := exists_lintegral_cellDensityAvg_trace_le d hd cstar hcstar
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨min (min γa γb) (min γc (ε / 10 / ((b + 2) * Real.log 3))), by positivity, fun γ hγ hle n0 z hD ↦ ?_⟩
  obtain ⟨⟨hγ1, hγ2⟩, hγ3, hγ4⟩ : (γ ≤ γa ∧ γ ≤ γb) ∧ γ ≤ γc ∧ γ ≤ ε / 10 / ((b + 2) * Real.log 3) := by
    simpa only [le_min_iff] using hle
  obtain ⟨B, hB, HB⟩ := Hfin γ hγ hγ3 q hq
  set T : ℕ := ⌊Λ / (γ * Real.log 3)⌋₊ + b + 2
  have hT : 0 < T := by omega
  set β : ℝ := 2 * γ / (d + 2) * (1 - 2 * ε / 5) * (1 - q)
  have hq1' : 0 < 1 - q := by linarith
  have hε5 : 0 < 1 - 2 * ε / 5 := by linarith
  have hβ : 0 ≤ β := by positivity
  have hrate := rate_per_block (b := b) hε hε4 hqε hΛ hγ (by
    rw [le_div_iff₀ (by positivity)] at hγ4
    linarith)
  have hd2 : (0 : ℝ) < d + 2 := by positivity
  have hr : β * T * Real.log 3 ≤ (1 - ε / 5) * (2 * Λ / (d + 2) * q * (1 - q)) := by
    calc β * T * Real.log 3 = 2 / (d + 2) * (1 - q) * ((1 - 2 * ε / 5) * (γ * (T : ℝ) * Real.log 3)) := by ring
      _ ≤ 2 / (d + 2) * (1 - q) * ((1 - ε / 5) * q * Λ) := by gcongr
      _ = _ := by ring
  have hs : β * T * Real.log 3 ≤ 2 * (1 - q) * Λ := by
    refine hr.trans ?_
    have h1 : 2 / ((d : ℝ) + 2) ≤ 2 := div_le_self two_pos.le (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    calc (1 - ε / 5) * (2 * Λ / (d + 2) * q * (1 - q)) = (2 / (d + 2)) * ((1 - q) * Λ) * ((1 - ε / 5) * q) := by ring
      _ ≤ 2 * ((1 - q) * Λ) * (1 * 1) := by
        have h2 : 0 ≤ 1 - ε / 5 := by linarith
        have h3 : 1 - ε / 5 ≤ 1 := by linarith
        gcongr
      _ = _ := by ring
  set V : ℝ := (C / (volume (cube (latticePt (-n0) z) (-n0))).toReal) ^ q
  have hV : 0 ≤ V := Real.rpow_nonneg (div_nonneg hC.le ENNReal.toReal_nonneg) _
  set B0 : ℝ≥0∞ := ENNReal.ofReal ((((3 : ℝ) ^ (-n0)) ^ d)⁻¹ ^ q) * B
  have hB0 : B0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB.ne
  refine ⟨(18 * V + B0.toReal + 1) * Real.exp (10 * (β * T * Real.log 3)) * (3 : ℝ) ^ (β * n0), by positivity,
    fun M hM hrot μ hμ k ↦ ?_⟩
  have hD' := subset_closure.trans hD
  let a (k : ℕ) : ℝ≥0∞ := ∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z (-n0)
    (-(n0 + k)) (by omega) ∂M.P.toMeasure
  have ha : Antitone a := fun k k' hk ↦ Hmono γ hγ hγ2 M hM hrot μ hμ q hq hq1.le z (-n0) (-(n0 + k)) (-(n0 + k'))
    (by omega) (by omega)
  have h0 : a 0 ≤ ENNReal.ofReal (B0.toReal + 1) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
    rw [ENNReal.ofReal_toReal hB0]
    have key : ∀ (n : ℤ) (hn : n ≤ -n0), n = -n0 → ∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal
        (Matrix.trace (μ ω Q))) q hq z (-n0) n hn ∂M.P.toMeasure ≤ B0 := by
      rintro _ hn rfl
      exact HB M hM hrot μ hμ z (-n0) (-n0) hn hD'
    exact key _ _ (by simp)
  refine (le_rpow_of_blocks ha hT hV (by positivity) hβ hr hs h0
    (fun K hK ↦ H γ hγ hγ1 M hM hrot n0 z hD μ hμ K hK) k).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [mul_assoc _ ((3 : ℝ) ^ (β * n0)), ← Real.rpow_add (by norm_num), ← add_assoc]
  congr 2
  ring

/-- **(e.dm.interp) for almost every realization**: for `q ≤ q' < 1` the average at the order `q'` is at most the power
`(1 - q')/(1 - q)` of the average at the order `q` times the power `(q' - q)/(1 - q)` of the density of the cube. -/
theorem cellDensityAvg_traceMeasure_interpolate {d : ℕ} {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), traceMeasure A hA (frontier (cube (latticePt n z) n)) = 0) {q q' : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (hqq : q ≤ q') (hq1 : q' < 1) (z : Fin d → ℤ) {k n : ℤ} (h : n ≤ k) :
    cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (A Q))) q' hq' z k n h ≤
      cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (A Q))) q hq z k n h ^ ((1 - q') / (1 - q)) *
        (ENNReal.ofReal (Matrix.trace (A (cube (latticePt k z) k))) / volume (cube (latticePt k z) k)) ^
          ((q' - q) / (1 - q)) := by
  have hq0 : 0 < 1 - q := by linarith
  have e (q : ℝ) (hq : 0 < q) : cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (A Q))) q hq z k n h =
      cellDensityAvg (traceMeasure A hA) q hq z k n h := (Cells.cellDensityAvg_energyMeasureOf none hA q hq z k n h).symm
  rw [e, e, ← traceMeasure_apply hA (measurableSet_cube _ _)]
  exact cellDensityAvg_interpolate hfr hq hq' (div_nonneg (by linarith) hq0.le) (div_nonneg (by linarith) hq0.le)
    (by field_simp; ring) (by field_simp; ring) z h

/-- **Theorem 3.3(a), the means**, from (e.dm.frac.nu) at `ν = 0`: at every order `q' ∈ [q, 1)`,
`q = 1 - ε/(10(2d + 1))`, and at every depth, with a constant which does not depend on the law. -/
theorem exists_lintegral_cellDensityAvg_trace_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {ε q : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) (hq : 0 < q)
    (hq_eq : q = 1 - ε / (10 * (2 * d + 1)))
    (hblock : ∃ C Λ : ℝ, ∃ b : ℕ, ∃ γ1 : ℝ, 0 < C ∧ 1 ≤ Λ ∧ 0 < γ1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ → ∀ K : ℕ, 10 ≤ K →
        ∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z (-n0)
          (-(n0 + (K * (⌊Λ / (γ * Real.log 3)⌋₊ + b + 2) : ℕ))) (by omega) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((C / (volume (cube (latticePt (-n0) z) (-n0))).toReal) ^ q *
          (2 * Real.exp (-((1 - ε / 5) * (2 * Λ / (d + 2) * q * (1 - q)) * ((K : ℝ) - 2))) +
            16 * Real.exp (-(2 * (1 - q) * Λ * K))))) :
    ∃ γ1 : ℝ, 0 < γ1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
      ∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 →
        ∀ q' : ℝ, ∀ hq' : 0 < q', q ≤ q' → q' < 1 → ∃ C1 : ℝ, 0 < C1 ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ → ∀ k : ℕ,
          ∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q' hq' z (-n0) (-(n0 + k)) (by omega)
            ∂M.P.toMeasure ≤
          ENNReal.ofReal (C1 * (3 : ℝ) ^ (-(2 * γ / (d + 2) * (1 - 2 * ε / 5) * (1 - q') * ((n0 : ℝ) + k)))) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqε : 1 - ε / 50 ≤ q := by
    rw [hq_eq]
    have : ε / (10 * (2 * d + 1)) ≤ ε / 50 := div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
    linarith
  have hq1 : q < 1 := by
    rw [hq_eq]
    exact sub_lt_self _ (by positivity)
  obtain ⟨γa, hγa, Ha⟩ := exists_moment_rate d hd cstar hcstar hε hε4 hq hq1 hqε hblock
  obtain ⟨γb, hγb, Hb⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  obtain ⟨γc, hγc, Hc⟩ := Pressure.Energy.exists_energyCellMass_moment_le d hd cstar hcstar
  refine ⟨min γa (min γb γc), by positivity, fun γ hγ hle n0 z hD q' hq' hqq hq1' ↦ ?_⟩
  obtain ⟨hγ1, hγ2, hγ3⟩ : γ ≤ γa ∧ γ ≤ γb ∧ γ ≤ γc := by simpa only [le_min_iff] using hle
  obtain ⟨C1, hC1, H1⟩ := Ha γ hγ hγ1 n0 z hD
  obtain ⟨B, hB, HB⟩ := Hc γ hγ hγ3 1 one_pos
  have hq0 : 0 < 1 - q := by linarith
  set a : ℝ := (1 - q') / (1 - q)
  set b : ℝ := (q' - q) / (1 - q)
  have ha : 0 ≤ a := div_nonneg (by linarith) hq0.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hq0.le
  have hab : a + b = 1 := by
    simp only [a, b]
    field_simp
    ring
  set B0 : ℝ≥0∞ := ENNReal.ofReal ((((3 : ℝ) ^ (-n0)) ^ d)⁻¹ ^ (1 : ℝ)) * B
  have hB0 : B0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB.ne
  refine ⟨C1 ^ a * (B0.toReal + 1) ^ b, by positivity, fun M hM hrot μ hμ k ↦ ?_⟩
  set y : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Matrix.trace (μ ω (cube (latticePt (-n0) z) (-n0)))) /
    volume (cube (latticePt (-n0) z) (-n0))
  have hy : Measurable y :=
    (Pressure.Energy.measurable_energyCellMass hμ.2.1 none (measurableSet_cube _ _)).div_const _
  have hy1 : ∫⁻ ω, y ω ∂M.P.toMeasure ≤ ENNReal.ofReal (B0.toReal + 1) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
    rw [ENNReal.ofReal_toReal hB0]
    have := HB M hM hrot μ hμ none (latticePt (-n0) z) (-n0) (subset_closure.trans hD)
    simp only [ENNReal.rpow_one] at this
    exact this
  calc
    _ ≤ ∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z (-n0) (-(n0 + k)) (by omega) ^ a *
        y ω ^ b ∂M.P.toMeasure := by
      refine lintegral_mono_ae ?_
      filter_upwards [Hb γ hγ hγ2 M hM hrot μ hμ] with ω ⟨hA, h⟩
      exact cellDensityAvg_traceMeasure_interpolate hA (h none).2.1 hq hq' hqq hq1' z _
    _ ≤ (∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z (-n0) (-(n0 + k)) (by omega)
          ∂M.P.toMeasure) ^ a * (∫⁻ ω, y ω ∂M.P.toMeasure) ^ b :=
      ENNReal.lintegral_mul_norm_pow_le (measurable_cellDensityAvg_trace hμ.2.1 hq z _ _ (by omega)).aemeasurable
        hy.aemeasurable
        ha hb hab
    _ ≤ ENNReal.ofReal (C1 * (3 : ℝ) ^ (-(2 * γ / (d + 2) * (1 - 2 * ε / 5) * (1 - q)) * ((n0 : ℝ) + k))) ^ a *
        ENNReal.ofReal (B0.toReal + 1) ^ b := by
      gcongr
      exact H1 M hM hrot μ hμ k
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ha, ENNReal.ofReal_rpow_of_nonneg (by positivity) hb,
        ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hC1.le (by positivity), ← Real.rpow_mul (by norm_num)]
      have he : -(2 * γ / (d + 2) * (1 - 2 * ε / 5) * (1 - q)) * ((n0 : ℝ) + k) * a =
          -(2 * γ / (d + 2) * (1 - 2 * ε / 5) * (1 - q') * ((n0 : ℝ) + k)) := by
        have : (1 - q) * a = 1 - q' := mul_div_cancel₀ _ hq0.ne'
        linear_combination (-(2 * γ / (d + 2) * (1 - 2 * ε / 5)) * ((n0 : ℝ) + k)) * this
      rw [he]
      congr 1
      ring

end ScalarMultifractal.Dimension.Upper
