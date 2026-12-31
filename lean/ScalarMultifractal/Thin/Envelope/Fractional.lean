module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.partitionExponent
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Exponents.Dimension.Cells
import QuenchedIntermittency.Common.Rates.LogRate
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Dimension.Upper.Rate
import ScalarMultifractal.Frozen.block_fractional_moment
import ScalarMultifractal.Frozen.energyMeasureOf_apply
import ScalarMultifractal.Pressure.Energy.Average
import ScalarMultifractal.Thin.Envelope.Partition
import ScalarMultifractal.Thin.Envelope.Rates

/-! # Fractional moments (Lemma 9.12)

Source: `sections/09-thin.tex:134-142`. The block fractional moment of Lemma 5.7 on `A_*`, the passage
from the depths `K M_b + 2` to all depths, and the almost sure bound for the partition exponent. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

variable {d : ℕ}

private theorem cellDensityAvg_scale {m : Set (Vec d) → ℝ≥0∞} {q : ℝ} (hq : 0 < q) {z : Fin d → ℤ}
    {k n n' : ℤ} (h : n = n') (h1 : n ≤ k) (h2 : n' ≤ k) :
    cellDensityAvg m q hq z k n h1 = cellDensityAvg m q hq z k n' h2 := by
  subst h
  rfl

private theorem closure_central_subset (d : ℕ) :
    closure (cube (latticePt (-2) (0 : Fin d → ℤ)) (-2)) ⊆ cube (0 : Vec d) 0 := by
  rw [TwoLevel.latticePt_zero, Dimension.closure_cube_eq, Dimension.cube_eq_ball]
  exact Metric.closedBall_subset_ball (by norm_num)

/-- The rate per block: `(1 - ε) a q(1 - q) M_b log 3 ≤ (1 - ε/5) ϖ` for small `γ`. -/
private theorem block_rate_le {Λ γ ε c : ℝ} {b : ℕ} (hΛ : 1 ≤ Λ) (hγ : 0 < γ) (hε : 0 < ε) (hε1 : ε < 1)
    (hγb : γ ≤ ε / (4 * (b + 2))) (hc : 0 ≤ c) :
    (1 - ε) * (γ * c) * ((⌊Λ / (γ * Real.log 3)⌋₊ + b + 2 : ℕ) : ℝ) * Real.log 3 ≤
      (1 - ε / 5) * (Λ * c) := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have h1 : (⌊Λ / (γ * Real.log 3)⌋₊ : ℝ) * (γ * Real.log 3) ≤ Λ :=
    (le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity))
  have h2 : γ * ((b : ℝ) + 2) ≤ ε / 4 := by
    rw [le_div_iff₀ (by positivity)] at hγb
    linarith
  have h3 : γ * ((b : ℝ) + 2) * Real.log 3 ≤ ε / 4 * 2 := by gcongr
  push_cast
  calc _ = (1 - ε) * c * ((⌊Λ / (γ * Real.log 3)⌋₊ : ℝ) * (γ * Real.log 3) +
        γ * ((b : ℝ) + 2) * Real.log 3) := by ring
    _ ≤ (1 - ε) * c * (Λ + ε / 4 * 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h3) (mul_nonneg (by linarith) hc)
    _ ≤ c * ((1 - ε / 5) * Λ) := by
        rw [mul_comm (1 - ε) c, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hc
        nlinarith
    _ = _ := by ring

/-- Lemma 9.12 (fractional moments, `09-thin.tex:134–142`). The constants of §5 (`05-dimension.tex:95–110`)
are existential here, in the order of `block_fractional_moment`: `k_* ≥ 4` (`d` only), `C_cmp ≥ 1` (`d`,
`c_*`), and `C` (data).
For `q ∈ (0, 1)`, `ε ∈ (0, 1/4)`: `Λ ≥ 1` with (P2) `log(2C_tot) ≤ (ε/10)ϖ`, `b` the least integer
`≥ k_* + 4` with (P3) `3^{−bq/2} ≤ e^{−ϖ}`, and `γ₈` (data, `q`, `ε`); `M = ⌊Λ/(γ log 3)⌋`,
`M_b = M + b + 2`, `ϖ = 2Λq(1 − q)/(d + 2)`. At `ν = 0`, for `γ ≤ γ₈` there is `C₁` (data, `q`, `ε`,
`γ`) such that for every law and every energy measure, with
`F_N = ⨍_{P ∈ 𝒞_{−N}(A_*)} (tr 𝕐_P)^q` (`N ≥ 2`, here `N + 2`): each `F_N` is a.e. measurable with
finite mean; for `K ≥ 10` and `N = KM_b + 2`,
`𝔼 F_N ≤ C(2e^{−(1−ε/5)ϖ(K−2)} + 16e^{−2(1−q)ΛK})`; `𝔼 F_N` is nonincreasing in `N`; `𝔼 F_N ≤
C₁ 3^{−(1−ε)aq(1−q)N}` for every `N ≥ 2`; and almost surely `T̲(q; τ, A_*) ≥ T₀(q) − εaq(1 − q)`. -/
theorem fractional_moments_thin (d : ℕ) (hd : 2 ≤ d) :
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
    ∃ γ8 : ℝ, 0 < γ8 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ8 →
      let Mdep : ℕ := ⌊Λ / (γ * Real.log 3)⌋₊
      let Mb : ℕ := Mdep + b + 2
      let ϖ : ℝ := 2 * Λ / (d + 2) * q * (1 - q)
      let a : ℝ := 2 * γ / ((d : ℝ) + 2)
      ∃ C1 : ℝ, 0 < C1 ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        let F : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun N ω ↦
          cellDensityAvg (energyCellMass none (μ ω)) q hq 0 (-2)
            (-((N : ℤ) + 2)) (by omega)
        (∀ N : ℕ, AEMeasurable (F N) M.P.toMeasure ∧ ∫⁻ ω, F N ω ∂M.P.toMeasure < ⊤) ∧
        (∀ K : ℕ, 10 ≤ K →
          ∫⁻ ω, F (K * Mb) ω ∂M.P.toMeasure ≤
            ENNReal.ofReal (C * (2 * Real.exp (-((1 - ε / 5) * ϖ * ((K : ℝ) - 2))) +
              16 * Real.exp (-(2 * (1 - q) * Λ * K))))) ∧
        (∀ N N' : ℕ, N ≤ N' → ∫⁻ ω, F N' ω ∂M.P.toMeasure ≤ ∫⁻ ω, F N ω ∂M.P.toMeasure) ∧
        (∀ N : ℕ, ∫⁻ ω, F N ω ∂M.P.toMeasure ≤
          ENNReal.ofReal (C1 * (3 : ℝ) ^ (-((1 - ε) * a * q * (1 - q) * ((N : ℝ) + 2))))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          ((d * (q - 1) - a * q * (q - 1) - ε * a * q * (1 - q) : ℝ) : EReal) ≤
            liminf (fun N : ℕ ↦ partitionExponent (traceMeasure (μ ω) hA) q
              (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega) hq.ne'
              (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨kstar, hk, H⟩ := block_fractional_moment d hd
  refine ⟨kstar, hk, fun cstar hcstar ↦ ?_⟩
  obtain ⟨Ccmp, hCcmp, H⟩ := H cstar hcstar
  refine ⟨Ccmp, hCcmp, fun κ hκ ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H κ hκ
  set V : ℝ := (volume (cube (latticePt (-2) (0 : Fin d → ℤ)) (-2))).toReal
  refine ⟨max 1 (C / V), by positivity, fun q hq hq1 ε hε hε4 ↦ ?_⟩
  obtain ⟨Λ, hΛ, hΛ2, b, hb, hb1, hb2, γ1, hγ1, -, H⟩ := H q hq hq1 ε hε hε4
  obtain ⟨γ2, hγ2, H2⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  obtain ⟨γ3, hγ3, H3⟩ := Pressure.Energy.exists_lintegral_cellDensityAvg_le d hd cstar hcstar
  refine ⟨Λ, hΛ, hΛ2, b, hb, hb1, hb2, min (min γ1 γ2) (min γ3 (ε / (4 * (b + 2)))), by positivity,
    fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle3, hle4⟩ := hle
  obtain ⟨B, hB, H3⟩ := H3 γ hγ hle3 q hq
  intro Mdep Mb ϖ a
  have hq' : 0 < 1 - q := by linarith
  have hε' : 0 < 1 - ε := by linarith
  set β : ℝ := (1 - ε) * a * q * (1 - q)
  have hβ : 0 ≤ β := by positivity
  set B0 : ℝ≥0∞ := ENNReal.ofReal ((((3 : ℝ) ^ (-2 : ℤ)) ^ d)⁻¹ ^ q) * B
  have hB0 : B0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB.ne
  have hr : β * Mb * Real.log 3 ≤ (1 - ε / 5) * ϖ := by
    have h := block_rate_le hΛ hγ hε (by linarith) hle4 (show 0 ≤ 2 / ((d : ℝ) + 2) * q * (1 - q) by positivity)
    have e1 : β = (1 - ε) * (γ * (2 / ((d : ℝ) + 2) * q * (1 - q))) := by simp only [β, a]; ring
    have e2 : ϖ = Λ * (2 / ((d : ℝ) + 2) * q * (1 - q)) := by simp only [ϖ]; ring
    rw [e1, e2]
    exact h
  have hs : β * Mb * Real.log 3 ≤ 2 * (1 - q) * Λ := by
    refine hr.trans ?_
    have h1 : 2 / ((d : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have h2 : ϖ ≤ 1 * Λ * 1 * (1 - q) := by
      simp only [ϖ]
      rw [show 2 * Λ / ((d : ℝ) + 2) = 2 / ((d : ℝ) + 2) * Λ by ring]
      gcongr
    have h3 : 0 ≤ ϖ := by positivity
    nlinarith [mul_pos hq' (show 0 < Λ by linarith)]
  refine ⟨((18 * max 1 (C / V) + B0.toReal) * Real.exp (10 * (β * Mb * Real.log 3))) * (3 : ℝ) ^ (β * 2),
    by positivity, fun M hM hrot μ hμ ↦ ?_⟩
  intro F
  obtain ⟨-, H⟩ := H γ hγ hle1 M hM hrot 2 0 (closure_central_subset d)
  obtain ⟨Hm, Hb, Hmono⟩ := H μ hμ
  have eF (N : ℕ) (ω : ℤ → ShellField d) : F N ω = cellDensityAvg
      (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq 0 (-2) (-(2 + (N : ℤ))) (by omega) :=
    cellDensityAvg_scale hq (by ring) _ _
  have Hm' (N : ℕ) : AEMeasurable (F N) M.P.toMeasure ∧ ∫⁻ ω, F N ω ∂M.P.toMeasure < ⊤ := by
    rw [show F N = _ from funext (eF N)]
    exact Hm N
  have Hmono' (N N' : ℕ) (h : N ≤ N') : ∫⁻ ω, F N' ω ∂M.P.toMeasure ≤ ∫⁻ ω, F N ω ∂M.P.toMeasure := by
    simp only [eF]
    exact Hmono N N' h
  have Hb' (K : ℕ) (hK : 10 ≤ K) : ∫⁻ ω, F (K * Mb) ω ∂M.P.toMeasure ≤
      ENNReal.ofReal (max 1 (C / V) * (2 * Real.exp (-((1 - ε / 5) * ϖ * ((K : ℝ) - 2))) +
        16 * Real.exp (-(2 * (1 - q) * Λ * K)))) := by
    simp only [eF]
    refine (Hb K hK).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    calc (C / V) ^ q ≤ (max 1 (C / V)) ^ q :=
          Real.rpow_le_rpow (by positivity) (le_max_right _ _) hq.le
      _ ≤ _ := Real.rpow_le_self_of_one_le (le_max_left _ _) hq1.le
  have Hrate (N : ℕ) : ∫⁻ ω, F N ω ∂M.P.toMeasure ≤
      ENNReal.ofReal ((18 * max 1 (C / V) + B0.toReal) * Real.exp (10 * (β * Mb * Real.log 3)) *
        (3 : ℝ) ^ (β * 2) * (3 : ℝ) ^ (-(β * ((N : ℝ) + 2)))) := by
    have h0 : ∫⁻ ω, F 0 ω ∂M.P.toMeasure ≤ ENNReal.ofReal B0.toReal := by
      rw [ENNReal.ofReal_toReal hB0]
      exact (H3 M hM hrot μ hμ none (-2) le_rfl).2
    refine (Dimension.Upper.le_rpow_of_blocks (a := fun N ↦ ∫⁻ ω, F N ω ∂M.P.toMeasure)
      (fun N N' h ↦ Hmono' N N' h) (by omega : 0 < Mb) (by positivity) ENNReal.toReal_nonneg
      hβ hr hs h0 Hb' N).trans_eq ?_
    rw [mul_assoc _ ((3 : ℝ) ^ (β * 2)), ← Real.rpow_add (by norm_num)]
    congr 3
    ring
  refine ⟨Hm', Hb', Hmono', Hrate, ?_⟩
  filter_upwards [H2 γ hγ hle2 M hM hrot μ hμ, Dimension.Upper.ae_eventually_le_rpow_of_lintegral_le
    (fun N ↦ (Hm' N).1) (n := 2) (s := -β) fun N ↦ (Hrate N).trans_eq (by rw [add_comm (N : ℝ) 2, ← neg_mul])]
    with ω ⟨hA, _⟩ hω
  refine ⟨hA, ?_⟩
  have h1 : upperLogRate (fun N ↦ F N ω) ≤ ((-β : ℝ) : EReal) :=
    Common.qicommon_limsup_logRate_le fun u hu ↦ (hω u hu).mono fun k hk ↦ by rwa [add_comm (k : ℝ) 2]
  have h2 := Thin.Envelope.upperLogRate_partition_le (d := d) (q := q)
    (fun N ↦ Thin.Envelope.partitionSum_eq (energyCellMass none (μ ω)) hq N) h1
  refine le_trans ?_ (Thin.Envelope.partitionExponent_rates (traceMeasure (μ ω) hA) hq.ne').1.symm.le
  have e (N : ℕ) : ∑ Q ∈ cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega), traceMeasure (μ ω) hA Q ^ q =
      ∑ Q ∈ cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega), energyCellMass none (μ ω) Q ^ q :=
    Finset.sum_congr rfl fun Q hQ ↦ by
      rw [show traceMeasure (μ ω) hA Q = _ from
        energyMeasureOf_apply none hA (cubeCells_measurableSet _ _ _ _ Q hQ)]
  simp only [e]
  refine le_trans (le_of_eq ?_) (EReal.neg_le_neg_iff.2 h2)
  rw [← EReal.coe_neg]
  congr 1
  simp only [β]
  ring

end ScalarMultifractal
