module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.gradMatrix
public import IntermittentField.Frozen.Defs.inviscidSolution
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.testMatrix
import IntermittentField.Signed.Ninth.Main
import IntermittentField.Signed.NinthProof.Prob
import IntermittentField.Signed.NinthProof.Top
import MatrixChaos.Common.Sobolev.Basic.Dual

/-! Proof of `IntermittentField.centralNinth` (Remark 3.3; `sections/01-statements.tex:213-215`,
`sections/07-inviscid.tex:290-310`): the limit exists (`cnlim_isLimit`); a.s. `T ∈ H^{-γ/2}` iff `u⁰₀[e]` is
constant on `A_*` (`cnproof_top_iff`); the event has probability `< 1` (`cnproof_prob_lt_one`), so the moments
with `s ≤ γ/2` are infinite. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

theorem centralNinth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e : Vec d, vecDot e e = 1 →
      let Lν : {v : ℝ // 0 < v} → (ℤ → ShellField d) →
          (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) →
          ℝ := fun ν ω Φ ↦
        MatrixChaos.funPairing (MatrixChaos.testMatrix Φ) (fun x ↦ Matrix.vecMulVec
          ((cube (0 : Vec d) (-2)).indicator (fun y ↦ gradMatrix ν.2 0 ω y *ᵥ e) (WithLp.ofLp x)) e)
      let IsLimit : ((ℤ → ShellField d) →
          (Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) →
          ℝ) → ℝ → ℝ → Prop := fun T s p ↦
        (∀ ω, IsLinearMap ℝ (T ω)) ∧
        (∀ ν : {v : ℝ // 0 < v}, AEMeasurable (fun ω ↦
          MatrixChaos.sobolevNegNorm s (fun Φ ↦ Lν ν ω Φ - T ω Φ)) M.P.toMeasure) ∧
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω,
            MatrixChaos.sobolevNegNorm s (fun Φ ↦ Lν ν ω Φ - T ω Φ) ^ p ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0)
      (∃ T, ∀ s : ℝ, γ / 2 < s → ∀ p : ℝ, 1 ≤ p → IsLimit T s p) ∧
      ∀ T, (∃ s p : ℝ, γ / 2 < s ∧ 1 ≤ p ∧ IsLimit T s p) →
        (∀ᵐ ω ∂M.P.toMeasure, MatrixChaos.sobolevNegNorm (γ / 2) (T ω) < ⊤ ↔
          ∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a) ∧
        M.P.toMeasure {ω | ∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a} < 1 ∧
        ∀ s : ℝ, s ≤ γ / 2 → ∀ p : ℝ, 1 ≤ p →
          ∫⁻ ω, MatrixChaos.sobolevNegNorm s (T ω) ^ p ∂M.P.toMeasure = ⊤ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hlimit⟩ := IntermittentField.cnlim_isLimit d hd cstar hcstar
  obtain ⟨γ₂, h₂, htop⟩ := IntermittentField.cnproof_top_iff d hd cstar hcstar
  obtain ⟨γ₃, h₃, hprob⟩ := IntermittentField.cnproof_prob_lt_one d hd cstar hcstar
  obtain ⟨γ₄, h₄, hnm⟩ := IntermittentField.cnproof_nullMeasurable d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min h₁ h₂) (lt_min h₃ h₄),
    fun γ hγ hle M hM hrot e he ↦ ?_⟩
  have l₁ : γ ≤ γ₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have l₂ : γ ≤ γ₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have l₃ : γ ≤ γ₃ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l₄ : γ ≤ γ₄ := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨T, hT⟩ := hlimit γ hγ l₁ M hM hrot e he
  refine ⟨⟨T, hT⟩, fun T' ⟨s, p, hs, hp, hT'⟩ ↦ ?_⟩
  have he0 : e ≠ 0 := by rintro rfl; simp [vecDot] at he
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hiff := htop γ hγ l₂ M hM hrot e he0 T' s p hp0 hT'
  have hlt := hprob γ hγ l₃ M hM hrot e he
  refine ⟨hiff, hlt, fun s' hs' p' hp' ↦ ?_⟩
  have hnmS := hnm γ hγ l₄ M hM hrot e
  have hpos : 0 < M.P.toMeasure {ω | ∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a}ᶜ := by
    rw [prob_compl_eq_one_sub₀ hnmS]
    exact tsub_pos_of_lt hlt
  refine eq_top_iff.2 ?_
  calc (⊤ : ℝ≥0∞) = ⊤ * M.P.toMeasure {ω | ∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a}ᶜ := by
        rw [ENNReal.top_mul hpos.ne']
    _ = ∫⁻ ω, {ω | ∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a}ᶜ.indicator
          (fun _ ↦ (⊤ : ℝ≥0∞)) ω ∂M.P.toMeasure := (lintegral_indicator_const₀ hnmS.compl _).symm
    _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hiff] with ω hω
        by_cases hmem : ω ∈ {ω | ∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a}ᶜ
        · rw [Set.indicator_of_mem hmem]
          have h1 : MatrixChaos.sobolevNegNorm (γ / 2) (T' ω) = ⊤ := by
            by_contra hne
            exact hmem (hω.1 (lt_top_iff_ne_top.2 hne))
          have h2 : MatrixChaos.sobolevNegNorm s' (T' ω) = ⊤ :=
            top_le_iff.1 (h1.symm.le.trans (MatrixChaos.sobolevNegNorm_mono hs' _))
          rw [h2, ENNReal.top_rpow_of_pos (zero_lt_one.trans_le hp')]
        · rw [Set.indicator_of_notMem hmem]; exact zero_le

end

end IntermittentField.Provider
