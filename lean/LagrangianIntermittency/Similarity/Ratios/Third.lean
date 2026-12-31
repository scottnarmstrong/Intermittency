module

public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.dissipation
public import LagrangianIntermittency.Frozen.dissipation_inner_le_oscillation
public import IntermittentField.Frozen.Defs.chainOscillation
import IntermittentField.Exponents.Oscillation.Sum.Sum
import LagrangianIntermittency.Similarity.Ratios.Cell
import LagrangianIntermittency.Similarity.Ratios.First
import LagrangianIntermittency.Similarity.Ratios.Sigma
import AnomalousScaling.Frozen.subcube_subset_cube
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.Defs.Solutions

/-!
# The third ratio, pointwise

`(τ_n D_Q[ξ])^{1/2} / (3^{n+2} M_{n+2}(Q̂)) ≤ C (1 + ℰ)²` for `Q̂ = y + □_{n+2} ⊆ □_m` and `ℰ = ℰ_{1/32}(Q̂)`:
Lemma 4.1(b) on `Q̂` (`01-statements.tex:468`), `σ̄_{n+2} ≤ K σ̄_n` and `ℰ_{1/8} ≤ ℰ_{1/32}` (`04:58`). The
quotient is `0` when its denominator vanishes.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `Q̂ = y + □_{n+2} ⊆ □_m` for a cell `y ∈ 𝒞_n(□_{m-2})` (`04:58`). -/
theorem liratio_hat_subset {m n : ℤ} (hnm : n + 2 ≤ m) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n (m - 2)) : cube (latticePt n y) (n + 2) ⊆ cube 0 m := by
  have h := (subcube_subset_cube (n := n) (k := n + 2) (k' := n + 2) (l := m) le_rfl hnm
    (v := y) (x := 0) (by
      refine ⟨fun i ↦ ?_, by simpa only [sub_zero] using hy⟩
      simp)).2.1
  have h0 : latticePt n (0 : Fin d → ℤ) = 0 := by
    ext i
    simp [latticePt]
  rwa [h0] at h

/-- The third ratio of Proposition 3.10, pointwise. -/
theorem liratio_third (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ {m n : ℤ} {y : Fin d → ℤ}, n + 2 ≤ m → cube (latticePt n y) (n + 2) ⊆ cube 0 m →
    ∀ (ξ : Vec d) (ω : ℤ → ShellField d),
      Real.sqrt (diffusiveTime M n * dissipation M m (cube (latticePt n y) n) ξ ω) /
          ((3 : ℝ) ^ (n + 2) * chainOscillation M m ξ n y (n + 2) ω) ≤
        C * (1 + cubeError M m (latticePt n y) (n + 2) (1 / 32) ω) ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₁, hC₁, H⟩ := dissipation_inner_le_oscillation d hd cstar hcstar
  obtain ⟨K, γ₀, hK, hγ₀, HS⟩ := liratio_sigmaBar_succ_le d hd cstar hcstar
  refine ⟨Real.sqrt (C₁ * K), γ₀, Real.sqrt_pos.2 (by positivity), hγ₀,
    fun γ hγ hγc M hM hRot m n y hnm hQ ξ ω ↦ ?_⟩
  obtain ⟨w, hw, -, hD, hosc⟩ := liratio_exists_restrict M m hQ ξ ω
  have hb := H γ M hM hRot m (latticePt n y) (n + 2) hnm ω w hw
  have hs0 : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have hss := HS γ hγ hγc M hM hRot n
  have hinner : cube (latticePt n y) n ⊆ cube (latticePt n y) (n + 2) := by
    simpa only [add_sub_cancel_right] using cube_sub_two_subset (latticePt n y) (n + 2)
  simp only [add_sub_cancel_right] at hb
  rw [← hD _ hinner] at hb
  have hD0 : 0 ≤ dissipation M m (cube (latticePt n y) n) ξ ω := by
    rw [hD _ hinner]
    exact mul_nonneg M.nu_pos.le (compare_average_nonneg fun p ↦ vecNormSq_nonneg _)
  have h0 : 0 ≤ cubeError M m (latticePt n y) (n + 2) (1 / 8) ω := homogErrorS_nonneg (by norm_num) ..
  have h1 : cubeError M m (latticePt n y) (n + 2) (1 / 8) ω ≤
      cubeError M m (latticePt n y) (n + 2) (1 / 32) ω :=
    homogErrorS_antitone (by norm_num) (by norm_num) ..
  have hosc0 := exosc_cubeOscillation_nonneg (cube (latticePt n y) (n + 2)) (n + 2) w.toFun
  have hch : chainOscillation M m ξ n y (n + 2) ω =
      cubeOscillation (cube (latticePt n y) (n + 2)) (n + 2) w.toFun := hosc.symm
  rw [hch]
  set D := dissipation M m (cube (latticePt n y) n) ξ ω
  set osc := cubeOscillation (cube (latticePt n y) (n + 2)) (n + 2) w.toFun
  set E8 := cubeError M m (latticePt n y) (n + 2) (1 / 8) ω
  set E := cubeError M m (latticePt n y) (n + 2) (1 / 32) ω
  have h3 : (1 + E8) ^ 4 ≤ (1 + E) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hD1 : D ≤ C₁ * K * sigmaBar M n * (1 + E) ^ 4 * osc ^ 2 := by
    calc D ≤ C₁ * sigmaBar M (n + 2) * (1 + E8) ^ 4 * osc ^ 2 := hb
      _ ≤ C₁ * (K * sigmaBar M n) * (1 + E) ^ 4 * osc ^ 2 := by gcongr
      _ = _ := by ring
  have hTD : diffusiveTime M n * D ≤
      (Real.sqrt (C₁ * K) * (1 + E) ^ 2 * ((3 : ℝ) ^ (n + 2) * osc)) ^ 2 := by
    have hpos : (0 : ℝ) < 3 ^ (2 * n) := zpow_pos (by norm_num) _
    calc diffusiveTime M n * D ≤ (3 : ℝ) ^ (2 * n) / sigmaBar M n *
          (C₁ * K * sigmaBar M n * (1 + E) ^ 4 * osc ^ 2) :=
          mul_le_mul_of_nonneg_left hD1 (by unfold diffusiveTime; positivity)
      _ = (3 : ℝ) ^ (2 * n) * (C₁ * K * (1 + E) ^ 4 * osc ^ 2) := by
          field_simp
      _ ≤ (3 : ℝ) ^ (2 * (n + 2)) * (C₁ * K * (1 + E) ^ 4 * osc ^ 2) :=
          mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega))
            (by positivity)
      _ = _ := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← liratio_three_sq]
          ring
  rcases (mul_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (n + 2)) hosc0).eq_or_lt with h | h
  · rw [← h, div_zero]
    positivity
  · rw [div_le_iff₀ h]
    exact (Real.sqrt_le_sqrt hTD).trans_eq (Real.sqrt_sq (by positivity))

end LagrangianIntermittency
