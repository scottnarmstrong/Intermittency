module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.dissipation
import IntermittentField.Frozen.exp_two_mul_height_and_bounds
import LagrangianIntermittency.Similarity.Moments.Core
import LagrangianIntermittency.Similarity.Moments.Sigma
import IntermittentField.Exponents.Conventions.Real
import LagrangianIntermittency.Similarity.Moments.Arith
import LagrangianIntermittency.Similarity.Ratios.Measurable
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import AnomalousScaling.Prelim.Pullback.Measurable

/-!
# Moments of the dissipation of a cell (Theorem 3.9, `04-similarity.tex:17-43`)

`limomA_target` is the statement of `log_dissipation_moment_sub_le`: the moments of `D_Q[ξ]/σ̄_m` and their
molecular form (`04-similarity.tex:45`). The first clause is `limomA_core` with the measurability of the dissipation
of a cell; the molecular clause replaces `H` by `γ (m - n) log 3` with `(e.height.id)`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Theorem 3.9 (`01-statements.tex:220–226`): moments of `D_Q[ξ]/σ̄_m` (`e.F.moments`), and the molecular form (its
last sentence), sharing `c♭`. -/
theorem limomA_target (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧
    (∀ R : ℝ, ∃ γR CR : ℝ, 0 < γR ∧ 0 ≤ CR ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γR →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
      ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      ∀ q : ℝ, 1 ≤ q → q ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H := height M.nu γ cstar m n
        let Y : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m) ^ q) ∂M.P.toMeasure
        (∀ y ∈ cellIndex d n (m - 2),
          AEMeasurable (fun ω ↦ dissipation M m (cube (latticePt n y) n) ξ ω) M.P.toMeasure) ∧
        0 < Y ∧ Y < ⊤ ∧
        |Real.log Y.toReal - 2 * q * (q - 1) / (d + 2) * H| ≤
          CR * (q + q ^ 2 * H / blockLength κ γ)) ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₁ C : ℝ, 0 < γ₁ ∧ 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      ∀ q : ℝ, 1 ≤ q → q ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let Y : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m) ^ q) ∂M.P.toMeasure
        0 < Y ∧ Y < ⊤ ∧
        |Real.log Y.toReal - 2 * q * (q - 1) / (d + 2) * (γ * (m - n) * Real.log 3)| ≤
          C * (q + q ^ 2 * γ * (m - n) / blockLength κ γ) := by
  obtain ⟨c, hc0, hc1, hcore⟩ := limomA_core d hd cstar hcstar κ hκ
  obtain ⟨γs, hγs, hγs4, -⟩ := limomA_sigma d hd cstar hcstar
  obtain ⟨γb, hγb, -, hblock⟩ := exconv_blockLength_threshold hκ.1 1 one_pos
  refine ⟨c, hc0, hc1, fun R ↦ ?_, fun Cmol hCmol ↦ ?_⟩
  · obtain ⟨γR, CR, hγR, hCR, h⟩ := hcore (max R 0) (le_max_right _ _)
    refine ⟨γR, CR, hγR, hCR, fun γ hγ hγc M hM hRot n m hnm hρ ξ hξ q hq hqc ↦ ?_⟩
    have : NeZero d := ⟨by omega⟩
    have hmeas : ∀ y ∈ cellIndex d n (m - 2),
        AEMeasurable (fun ω ↦ dissipation M m (cube (latticePt n y) n) ξ ω) M.P.toMeasure :=
      fun y hy ↦ (liratio_measurable_dissipation M m n _ ξ
        (liosc_cube_subset (j := n) (by omega) hy)).aemeasurable
    obtain ⟨h1, h2, h3⟩ := h γ hγ hγc M hM hRot n m hnm (hρ.trans (le_max_left _ _)) ξ hξ q hq hqc
    exact ⟨hmeas, h1, h2, h3⟩
  · obtain ⟨γR, CR, hγR, hCR, hcr⟩ := hcore Cmol hCmol
    refine ⟨min γR (min γb γs), 2 * CR + Cmol + 2, lt_min hγR (lt_min hγb hγs), by positivity,
      fun γ hγ hγc M hM hRot n m hnm hρ ξ hξ q hq hqc ↦ ?_⟩
    have : NeZero d := ⟨by omega⟩
    have hγR' : γ ≤ γR := hγc.trans (min_le_left _ _)
    have hγb' : γ ≤ γb := hγc.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hγs' : γ ≤ γs := hγc.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hB1, hB2⟩ := hblock γ hγ hγb'
    set h : ℝ := ((blockLength κ γ : ℤ) : ℝ) with hhdef
    have hh0 : 0 < h := by linarith
    have hρ' : molecularRatio M.nu γ cstar (n + 2) ≤ Cmol := hρ.trans (by
      rw [div_le_iff₀ hh0]; nlinarith only [hB1, hCmol])
    obtain ⟨hY0, hYt, hY⟩ := hcr γ hγ hγR' M hM hRot n m hnm hρ' ξ hξ q hq hqc
    refine ⟨hY0, hYt, ?_⟩
    set Ly := Real.log (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m) ^ q) ∂M.P.toMeasure).toReal
      with hLy
    set H := height M.nu γ cstar m n with hH
    -- the height identity
    obtain ⟨-, hmax, hHt⟩ := exp_two_mul_height_and_bounds cstar hcstar γ ⟨hγ, hγs'.trans hγs4⟩ M.nu
      M.nu_pos.le n m (by omega)
    have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hl32 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have hmn : (2 : ℝ) ≤ (m : ℝ) - n := by exact_mod_cast (by omega : (2 : ℤ) ≤ m - n)
    set ϱ := molecularRatio M.nu γ cstar (n + 2) with hϱ
    have hϱ0 : 0 ≤ ϱ := by
      rw [hϱ]; unfold molecularRatio; have := hcstar.1; positivity
    set t := γ * ((m : ℝ) - n - 2) * Real.log 3 with ht
    set u := γ * ((m : ℝ) - n) with hu
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have ht0 : 0 ≤ t := by rw [ht]; have : (0 : ℝ) ≤ (m : ℝ) - n - 2 := by linarith
                           positivity
    have htT : t = u * Real.log 3 - 2 * γ * Real.log 3 := by rw [ht, hu]; ring
    have hH1 : t / (1 + ϱ) ≤ H := (le_max_left _ _).trans hmax
    have hH2 : t - t * ϱ ≤ t / (1 + ϱ) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith only [mul_nonneg ht0 (sq_nonneg ϱ)]
    have hHT : H ≤ u * Real.log 3 := by
      have : t ≤ u * Real.log 3 := by rw [htT]; nlinarith only [mul_nonneg hγ.le hl3]
      exact hHt.trans this
    have hTH : u * Real.log 3 - H ≤ 2 * γ * Real.log 3 + u * Real.log 3 * (Cmol / h) := by
      have h1 : t * ϱ ≤ (u * Real.log 3) * (Cmol / h) := by
        have : t ≤ u * Real.log 3 := by rw [htT]; nlinarith only [mul_nonneg hγ.le hl3]
        exact mul_le_mul this (hρ.trans le_rfl) hϱ0 (mul_nonneg hu0 hl3)
      linarith only [hH1, hH2, h1, htT]
    -- orders
    have hqγ : q * γ ≤ 1 := by
      have hP := limomA_order (mul_pos hγ hh0) (hqc.trans (le_refl _))
      have hs1 : Real.sqrt (γ * h) ≤ 1 := Real.sqrt_le_one.2 hB2
      have h3 : q * h * γ ≤ 1 := hP.trans ((mul_le_mul_of_nonneg_right hc1 (Real.sqrt_nonneg _)).trans
        (by simpa using hs1))
      nlinarith only [h3, hB1, mul_nonneg (by linarith : 0 ≤ q) hγ.le]
    have hq0 : 0 < q := by linarith
    set W := q ^ 2 / h with hW
    have hW0 : 0 ≤ W := by positivity
    set Bq := 2 * q * (q - 1) / ((d : ℝ) + 2) with hBq
    have hd4 : (4 : ℝ) ≤ d + 2 := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                     linarith
    have hB0 : 0 ≤ Bq := by rw [hBq]; have : 0 ≤ q - 1 := by linarith
                            positivity
    have hB1' : Bq ≤ q ^ 2 / 2 := by
      rw [hBq, div_le_iff₀ (by positivity)]; nlinarith only [hd4, hq, sq_nonneg q]
    have e1 : q ^ 2 * H / h = W * H := by rw [hW]; ring
    have e2 : q ^ 2 * γ * ((m : ℝ) - n) / h = W * u := by rw [hW, hu]; ring
    rw [e1] at hY
    rw [e2]
    have f1 := mul_le_mul_of_nonneg_left hHT hW0
    have f2 : W * (u * Real.log 3) ≤ W * (u * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl32 hu0) hW0
    have hTH0 : 0 ≤ u * Real.log 3 - H := by linarith only [hHT]
    have f3 := mul_le_mul_of_nonneg_right hB1' hTH0
    have f4 := mul_le_mul_of_nonneg_left hTH (by positivity : 0 ≤ q ^ 2 / 2)
    have f5 : q ^ 2 * γ ≤ q := by nlinarith only [hqγ, hq0]
    have f6 : q ^ 2 / 2 * (u * Real.log 3 * (Cmol / h)) = Cmol / 2 * (W * (u * Real.log 3)) := by
      rw [hW]; ring
    have f7 : Cmol / 2 * (W * (u * Real.log 3)) ≤ Cmol / 2 * (W * (u * 2)) :=
      mul_le_mul_of_nonneg_left f2 (by positivity)
    have f8 : q ^ 2 / 2 * (2 * γ * Real.log 3) ≤ 2 * q := by
      have : q ^ 2 / 2 * (2 * γ * Real.log 3) = (q ^ 2 * γ) * Real.log 3 := by ring
      rw [this]; nlinarith only [mul_le_mul f5 hl32 hl3 hq0.le]
    have g1 : Bq * H = Bq * (u * Real.log 3) - Bq * (u * Real.log 3 - H) := by ring
    have g2 := mul_nonneg hCR hW0
    have g3 := mul_le_mul_of_nonneg_left f1 hCR
    have g4 := mul_le_mul_of_nonneg_left f2 hCR
    have g5 := mul_nonneg hCmol hW0
    have g6 := mul_nonneg hCR hu0
    have g7 := mul_nonneg hW0 hu0
    rw [abs_le] at hY ⊢
    have hmul : (2 * CR + Cmol + 2) * (q + W * u) = 2 * CR * q + Cmol * q + 2 * q +
        (2 * CR + Cmol + 2) * (W * u) := by ring
    constructor <;> nlinarith only [hY, f3, f4, f6, f7, f8, g1, g3, g4, g7, hmul, mul_nonneg hCmol hq0.le,
      mul_nonneg hCR hq0.le, mul_nonneg hB0 hTH0, mul_nonneg hCmol g7, mul_nonneg hCR g7, hCR, hCmol, hq0]

end

end LagrangianIntermittency
