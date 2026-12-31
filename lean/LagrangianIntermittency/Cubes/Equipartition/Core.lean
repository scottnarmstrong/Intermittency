module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import LagrangianIntermittency.Frozen.Defs.dissipation
import LagrangianIntermittency.Cubes.Equipartition.Cells
import LagrangianIntermittency.Cubes.Equipartition.Chi
import LagrangianIntermittency.Cubes.Equipartition.Delta
import LagrangianIntermittency.Cubes.Equipartition.Measurable
import LagrangianIntermittency.Cubes.Equipartition.Moment
import LagrangianIntermittency.Cubes.Equipartition.Small
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion

/-! # The equipartition estimate (Lemma 4.2, `03-cubes.tex:28-47`)

For `K ≥ 2`, `n = m - K`: `𝔼[max_P |D_P[ξ]/σ̄_m - 1|] ≤ (21·3^{dK} + 3)(η^{1/2} + η + η²)` with
`η = A √γ |log γ|`, `A` and the threshold depending only on `d`, `c_*` and `K`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

theorem liequi_core (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (K : ℕ) (hK : 2 ≤ K) :
    ∃ A γ₀ : ℝ, 0 < A ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m n : ℤ, n + K = m → ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      AEMeasurable (fun ω ↦ ⨆ y : cellIndex d n m,
        |dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m - 1|) M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (⨆ y : cellIndex d n m,
        |dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m - 1|) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((21 * (3 : ℝ) ^ (d * K) + 3) *
        (Real.sqrt (A * Real.sqrt γ * |Real.log γ|) + A * Real.sqrt γ * |Real.log γ| +
          (A * Real.sqrt γ * |Real.log γ|) ^ 2)) := by
  obtain ⟨Cχ, γχ, hγχ, hγχ4, hχ⟩ := liequi_abs_log_chi_le d hd cstar hcstar
  obtain ⟨CΔ, cΔ, hCΔ, hcΔ, hΔ⟩ := liequi_delta_L2 d hd cstar hcstar
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set N : ℝ := (3 : ℝ) ^ (d * K) with hN
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  set B1 : ℝ := |Cχ| + K * Real.log 3 with hB1
  have hB10 : 0 ≤ B1 := by positivity
  set A : ℝ := 2 * B1 + (N + 1) * CΔ with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨γ₁, hγ₁, hγ₁e, hγ₁s⟩ := liequi_exists_small (δ := 1 / (4 * (B1 + 1))) (by positivity)
  refine ⟨A, min (min γχ cΔ) γ₁, hA0, lt_min (lt_min hγχ hcΔ) hγ₁, fun γ hγ hγc M hM hRot m n hn
    ξ hξ ↦ ?_⟩
  have hγχ' : γ ≤ γχ := hγc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγΔ : γ ≤ cΔ := hγc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ1 : γ ≤ γ₁ := hγc.trans (min_le_right _ _)
  have hγe : γ ≤ Real.exp (-1) := hγ1.trans hγ₁e
  have hγlt : γ < 1 := lt_of_le_of_lt hγe (by simp)
  have hlog1 : 1 ≤ |Real.log γ| := by
    have := (Real.log_le_iff_le_exp hγ).2 hγe
    linarith [neg_le_abs (Real.log γ)]
  have hsq0 : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hsγ : γ ≤ Real.sqrt γ := by
    have := Real.sq_sqrt hγ.le
    nlinarith [Real.sqrt_le_one.mpr hγlt.le]
  set s := Real.sqrt γ * |Real.log γ| with hs
  have hss : Real.sqrt γ ≤ s := le_mul_of_one_le_right hsq0.le hlog1
  have hγs : γ ≤ s := hsγ.trans hss
  have hs0 : 0 < s := by positivity
  have hsδ : s ≤ 1 / (4 * (B1 + 1)) := hγ₁s γ hγ hγ1
  have hB1s : B1 * s ≤ 1 / 4 := by
    calc B1 * s ≤ B1 * (1 / (4 * (B1 + 1))) := by gcongr
      _ ≤ 1 / 4 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hn' : n = m - K := by omega
  -- `ρ_K ≤ B1 s ≤ 1/4`
  have hρ : |Real.log (sigmaBar M n / sigmaBar M m)| ≤ B1 * s := by
    rw [hn']
    refine (hχ γ hγ hγχ' M hM hRot K m hK).trans ?_
    have h1 : Cχ * Real.sqrt γ * |Real.log γ| ≤ |Cχ| * s := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hs0.le
    have h2 : (K : ℝ) * γ * Real.log 3 ≤ K * Real.log 3 * s := by
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left hγs (by positivity)
    rw [hB1]; linarith
  have hnm : n ≤ m := by omega
  have hσ : 0 < sigmaBar M n / sigmaBar M m :=
    div_pos (Annealed.sigmaBar M n).2 (Annealed.sigmaBar M m).2
  have hχ1 : |sigmaBar M n / sigmaBar M m - 1| ≤ 2 * (B1 * s) := by
    have := Real.abs_exp_sub_one_le (x := Real.log (sigmaBar M n / sigmaBar M m))
      (hρ.trans (by linarith))
    rw [Real.exp_log hσ] at this
    linarith
  have hχhalf : 1 / 2 ≤ sigmaBar M n / sigmaBar M m := by
    linarith [neg_abs_le (sigmaBar M n / sigmaBar M m - 1)]
  have hcard : (Nat.card (cellIndex d n m) : ℝ) = N := by
    rw [Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow hnm, hN]
    have : (m - n).toNat = K := by omega
    rw [this]; push_cast; rfl
  obtain ⟨hΔm, hΔL2⟩ := hΔ γ hγ hγΔ M hM hRot n m hnm
  have hη : A * Real.sqrt γ * |Real.log γ| = A * s := by rw [hs]; ring
  have hL2 : eLpNorm (fun ω ↦ liequiDelta M m n ω) 2 M.P.toMeasure ≤ ENNReal.ofReal (A * s) := by
    refine hΔL2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hcard]
    have : (N + 1) * (CΔ * Real.sqrt γ) ≤ (N + 1) * CΔ * s := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hss (by positivity)
    rw [hA]; nlinarith
  have hΔ0 (ω : ℤ → ShellField d) : 0 ≤ liequiDelta M m n ω := by
    have := NeZero.mk (show d ≠ 0 by omega)
    unfold liequiDelta
    have h1 := liequi_cubeError_nonneg M m 0 m ω
    have h2 : 0 ≤ ∑ᶠ y : cellIndex d n m, (Real.sqrt 2 * cubeError M m (latticePt n y) n (1 / 8) ω +
        2 * cubeError M m (latticePt n y) n (1 / 8) ω ^ 2) :=
      finsum_nonneg fun y ↦ by have := liequi_cubeError_nonneg M m (latticePt n y) n ω; positivity
    positivity
  refine ⟨(liequi_measurable_max M hnm ξ).aemeasurable, ?_⟩
  rw [hη]
  have hX (ω : ℤ → ShellField d) : (⨆ y : cellIndex d n m,
      |dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m - 1|) ≤
      (21 * N + 3) * (Real.sqrt (liequiDelta M m n ω) + liequiDelta M m n ω +
        liequiDelta M m n ω ^ 2) := by
    refine Real.iSup_le (fun y ↦ ?_) (by have := hΔ0 ω; positivity)
    have := liequi_cell_le d hd cstar hcstar γ M hM hRot hnm ξ hξ ω hχhalf y
    rwa [hcard] at this
  have := liequi_lintegral_le (μ := M.P.toMeasure) hΔm hΔ0 (C := 21 * N + 3) (by positivity) hX
    (by positivity) hL2
  exact this

end LagrangianIntermittency
