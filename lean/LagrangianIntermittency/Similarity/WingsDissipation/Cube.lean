module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.dissipation
import LagrangianIntermittency.Frozen.log_dissipation_moment_sub_le
import LagrangianIntermittency.Similarity.WingsGradient.Cells
import LagrangianIntermittency.Similarity.Ratios.Measurable
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Proof.Recurrence.Observations

/-!
# Theorem 3.11, Steps 1 and 2 for `Z = D_Q[ξ]/σ̄_m` (`sections/04:98-111`)

`liwd_cube` combines the moment bounds `(e.F.moments)` of Theorem 3.9 (`log_dissipation_moment_sub_le`,
`F(t) = 2bt(t-1)`, i.e. `(β, v) = (-2b, 4b)`, `δ = C/h`, `K₀ = K p`) with Lemma 4.4
(`liwa_upper`, `liwa_lower`) on the uniform random cell, at `t₀ = 1`, `t₁ = 2p`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency.WingsGradient
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.WingsDissipation

noncomputable section

variable {d : ℕ}

/-- Steps 1-2 of the proof of Theorem 3.11 for `Z = D_Q[ξ]/σ̄_m`: Lemma 4.4 at `β = -2b`,
`v = 4b`, `t₀ = 1`, `t₁ = 2p`, `δ = C/h`, `K₀ = K p`. -/
theorem liwd_cube (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ R : ℝ, ∃ γhat C K : ℝ, 0 < γhat ∧ 1 ≤ C ∧ 0 ≤ K ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γhat →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ m n : ℤ, n + 2 ≤ m →
    molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 1 ≤ p → 2 * p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      let b : ℝ := 1 / (d + 2)
      let H : ℝ := height M.nu γ cstar m n
      let δ : ℝ := C / blockLength κ γ
      let Pr : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        if Real.exp (2 * b * (2 * p - 1) * H) ≤
          dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m then 1 else 0) ∂M.P.toMeasure
      0 < H →
      Pr ≤ ENNReal.ofReal (Real.exp (-(4 * b / 2 - δ) * p ^ 2 * H + K * p)) ∧
      ∀ s : ℝ, 0 < s → 3 * s ≤ p →
        2 * δ * (p + 3 * s) ^ 2 * H + 2 * (K * p) + Real.log 4 ≤ 4 * b / 2 * s ^ 2 * H →
        ENNReal.ofReal (Real.exp (-(4 * b / 2 * p ^ 2 + 3 * (4 * b) * p * s + 4 * (4 * b) * s ^ 2 +
          δ * (p + 2 * s) ^ 2) * H - K * p - Real.log 2)) ≤ Pr := by
  obtain ⟨cflat, hc, hc1, hmom⟩ := log_dissipation_moment_sub_le d hd cstar hcstar κ hκ
  refine ⟨cflat, hc, hc1, fun R ↦ ?_⟩
  obtain ⟨γR, CR, hγR, hCR, hR⟩ := hmom.1 R
  refine ⟨γR, CR + 1, 2 * CR, hγR, by linarith, by positivity, ?_⟩
  intro γ hγ0 hγγ M hM hrot m n hnm hρ p hp hp2 ξ hξ
  have : NeZero d := ⟨by omega⟩
  intro b H δ Pr hH
  have hb : 0 < b := by positivity
  set T := cellIndex d n (m - 2) with hT
  have hfin : T.Finite := finite_cellIndex d n (m - 2)
  have : Fintype T := hfin.fintype
  have : Nonempty T := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
  have hsub (y : T) : cube (latticePt n y) n ⊆ cube (0 : Vec d) m :=
    liosc_cube_subset (j := n) (by omega) y.2
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  set Z : T → (ℤ → ShellField d) → ℝ := fun y ω ↦
    dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m with hZ
  have hZm : ∀ y : T, Measurable (Z y) := fun y ↦
    (liratio_measurable_dissipation M m n _ ξ (hsub y)).div_const _
  have hZ0 : ∀ y ω, 0 ≤ Z y ω := fun y ω ↦
    div_nonneg (compare_average_nonneg fun x ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)) hσ.le
  have hh0 : (0 : ℝ) ≤ (blockLength κ γ : ℤ) := by
    unfold blockLength; exact_mod_cast Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hδ : 0 ≤ δ := div_nonneg (by linarith) hh0
  have hK : 0 ≤ 2 * CR * p := by positivity
  have hmom' : ∀ t, 1 ≤ t → t ≤ 2 * p →
      0 < ∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦ Z y ω ^ t) ∂M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦ Z y ω ^ t) ∂M.P.toMeasure < ⊤ ∧
      |Real.log (∫⁻ ω, ENNReal.ofReal (cellAvg T fun y ↦ Z y ω ^ t) ∂M.P.toMeasure).toReal -
        (-(2 * b) * t + 4 * b / 2 * t ^ 2) * H| ≤ δ * t ^ 2 * H + 2 * CR * p := fun t ht1 ht2 ↦ by
    obtain ⟨-, h1, h2, h3⟩ := hR γ hγ0 hγγ M hM hrot n m hnm hρ ξ hξ t ht1
      (ht2.trans hp2)
    refine ⟨h1, h2, ?_⟩
    have e : (-(2 * b) * t + 4 * b / 2 * t ^ 2) * H = 2 * t * (t - 1) / (d + 2) * H := by
      simp only [b]; field_simp; ring
    rw [e]
    refine h3.trans ?_
    have e1 : CR * (t ^ 2 * H / blockLength κ γ) ≤ δ * t ^ 2 * H := by
      have : 0 ≤ t ^ 2 * H / blockLength κ γ := div_nonneg (by positivity) hh0
      simp only [δ]
      rw [show (CR + 1) / (blockLength κ γ : ℝ) * t ^ 2 * H = (CR + 1) * (t ^ 2 * H / blockLength κ γ)
        by ring]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ht2 hCR]
  have hpb : (-(2 * b) + 4 * b * p) = 2 * b * (2 * p - 1) := by ring
  have hup := liwa_upper M.P.toMeasure T hZm hZ0 (β := -(2 * b)) (v := 4 * b) (t₀ := 1)
    (t₁ := 2 * p) (by positivity) one_pos (by linarith) hδ hK hH hmom' ⟨hp, by linarith⟩
  rw [hpb] at hup
  refine ⟨hup, fun s hs hs3 hcond ↦ ?_⟩
  have hlow := liwa_lower M.P.toMeasure T hZm hZ0 (β := -(2 * b)) (v := 4 * b) (t₀ := 1)
    (t₁ := 2 * p) (by positivity) one_pos (by linarith) hδ hK hH hmom' hp hs (by linarith)
    (by linarith)
  rw [hpb] at hlow
  exact hlow

end

end LagrangianIntermittency.WingsDissipation
