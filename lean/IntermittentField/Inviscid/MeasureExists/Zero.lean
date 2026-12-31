module

public import IntermittentField.Inviscid.MeasureExists.Estimate
public import IntermittentField.Inviscid.MeasureExists.Restrict
public import IntermittentField.Inviscid.Measure.Assembly.Main
public import IntermittentField.Inviscid.Measure.Interior.Moments
public import IntermittentField.Inviscid.Measure.FacesMom.Main
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
import IntermittentField.Inviscid.Balance.LpLim.Main

/-!
# Existence of the energy measure at scale `m = 0` (Theorem 3.1(d), 07:252-281)

`ivmex_exists_zero`: for `γ ≤ γ_A` the random measure `μ ω = Mg ω |_D` (which has no mass on `∂D`), with `Mg` from `ivmeasA_measure`,
satisfies `IsEnergyMeasure M 0 μ`. For `p ≥ 1` the convergence is `ivmex_key`, fed with the moments of
`ivmeasA_faces_moments` (boundary layer), `ivmeasA_moments` (traces of `Mg`), `ivmeasA_moments_total` and
`ivpre_R_moments` (total masses) and `ivmeasA_interior` (test functions); the exponents `p < 1` follow from `p = 1`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Metric Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

/-- **Existence of the energy measure at `m = 0`.** -/
theorem ivmex_exists_zero (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ μ, IsEnergyMeasure M 0 μ ∧ ∀ ω, μ ω (frontier (cube (0 : Vec d) 0)) = 0 := by
  have : NeZero d := ⟨by omega⟩
  have hc := hcstar.1
  obtain ⟨γ₁, h₁, hms⟩ := ivmeasA_measure d hd cstar hcstar
  obtain ⟨γ₂, h₂, hin⟩ := ivmeasA_interior d hd cstar hcstar
  obtain ⟨γ₃, h₃, hmo⟩ := ivmeasA_moments d hd cstar hcstar
  obtain ⟨γ₄, h₄, hto⟩ := ivmeasA_moments_total d hd cstar hcstar
  obtain ⟨γ₅, h₅, hR⟩ := ivpre_R_moments d cstar hc
  obtain ⟨C1, Ctail, hC1, hCt, hfa⟩ := ivmeasA_faces_moments d cstar hc
  obtain ⟨γ₆, h₆, hfa⟩ := hfa Ctail le_rfl
  refine ⟨min (min (min γ₁ γ₂) (min γ₃ γ₄)) (min γ₅ γ₆),
    lt_min (lt_min (lt_min h₁ h₂) (lt_min h₃ h₄)) (lt_min h₅ h₆), fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨l₁, l₂⟩, l₃, l₄⟩, l₅, l₆⟩ := hle
  obtain ⟨σ₀, Mg, G, i, hσ, hGm, hG1, -, -, hmeas, hpsd, hconv⟩ := hms γ hγ l₁ M hM hrot
  obtain ⟨μ, hμ⟩ : ∃ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
      ∀ ω, μ ω = (Mg ω).restrict (ball (0 : Vec d) (1 / 2)) := ⟨_, fun _ ↦ rfl⟩
  have hcar : ∀ ω E, MeasurableSet E → μ ω E = μ ω (E ∩ ball (0 : Vec d) (1 / 2)) := fun ω E hE ↦ by
    rw [hμ]; exact ivmex_restrict_carried _ E hE
  have hmeasμ : ∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E := fun E hE ↦ by
    simp only [hμ, VectorMeasure.restrict_apply _ measurableSet_ball hE]
    exact hmeas _ (hE.inter measurableSet_ball)
  have hpsdμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef := fun ω E hE ↦ by
    rw [hμ]; exact ivmex_restrict_psd _ (hpsd ω) E hE
  have core : ∀ p : ℝ, 1 ≤ p → ∀ F : Vec d → ℝ, Continuous F →
      Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
        (matrixOperatorNorm (ivmeasC_A M ν ω F - ∫ᵛ x, F x ∂•μ ω) ^ p) ∂M.P.toMeasure)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    intro p hp F hF
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    obtain ⟨hsq, hfa⟩ := hfa γ hγ l₆
    obtain ⟨Cp, hCp, hfp⟩ := hfa p hp
    obtain ⟨hα1, hα2⟩ := ivpre_alpha_mem_Ico hCt hγ hsq
    set α := ivpre_alpha Ctail γ
    have hc3 : 0 < 1 / (2 * p * Real.log 3) := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 3)
      positivity
    set T : ℝ → ℝ≥0∞ := fun δ ↦
      ENNReal.ofReal (Cp * (δ ^ (2 * α - 1) + δ ^ (1 / (2 * p * Real.log 3)))) ^ p with hT
    have hexp : ∀ e : ℝ, 0 < e → Tendsto (fun δ : ℝ ↦ δ ^ e) (𝓝[>] 0) (𝓝 0) := fun e he ↦ by
      have := (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto
      rw [Real.zero_rpow he.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hTlim : Tendsto T (𝓝[>] 0) (𝓝 0) := by
      have h := ((hexp (2 * α - 1) (by linarith)).add (hexp _ hc3)).const_mul Cp
      rw [add_zero, mul_zero] at h
      have := ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto _).comp h)
      rwa [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp0] at this
    have hpre1 : ∀ (ν : {v : ℝ // 0 < v}) (δ : ℝ), 0 < δ → δ < 1 / 4 →
        ∫⁻ ω, ivmeasA_tau M ν ω (thickening δ (frontier (ball (0 : Vec d) (1 / 2)))) ^ p
          ∂M.P.toMeasure ≤ T δ := by
      intro ν δ hδ _
      have h := ENNReal.rpow_le_rpow (hfp M hM hrot ν 0 (1 / 2) (by norm_num) δ hδ) hp0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h
      exact h
    obtain ⟨B, hB, hBle⟩ := hR γ hγ l₅ (2 * p)
    obtain ⟨K, hK, hKle⟩ := hto γ hγ l₄ p hp0
    refine ivmex_key M μ hpsdμ hcar hmeasμ hp0 (T := T) hTlim
      (Kt := K + ENNReal.ofReal d ^ p * B) (ENNReal.add_ne_top.2 ⟨hK.ne, ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) hB.ne⟩) hpre1
      (fun ν ↦ (ivbal_g_moment M ν d hp0.le (hBle M hM hrot ν)).trans le_add_self) ?_ ?_ ?_ hF
    · intro δ hδ hδ4
      refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_)
        (hmo γ hγ l₃ M hM hrot σ₀ Mg G i hσ hGm hG1 hconv p hp0
          (thickening δ (frontier (ball (0 : Vec d) (1 / 2)))) isOpen_thickening (T δ)
          fun n ↦ hpre1 (ivbalNu σ₀ n) δ hδ hδ4)
      rw [hμ ω, VectorMeasure.restrict_apply _ measurableSet_ball isOpen_thickening.measurableSet]
    · refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_))
        ((hKle M hM hrot σ₀ Mg G i hσ hGm hG1 hconv).trans le_self_add)
      rw [hμ ω, VectorMeasure.restrict_apply _ measurableSet_ball MeasurableSet.univ, Set.univ_inter]
    · intro g ⟨hg1, hg2, hg3⟩
      refine ((hin γ hγ l₂ M hM hrot σ₀ Mg G i hσ hGm hG1 hconv).2 g hg1 hg2
        (by rw [ivmeasA_cube_zero]; exact hg3) p hp0).congr fun ν ↦ lintegral_congr fun ω ↦ ?_
      rw [hμ ω, ivmex_restrict_integral_test _ hg3]
  refine ⟨μ, ?_, fun ω ↦ ?_⟩
  swap
  · rw [hμ ω, ivmeasA_cube_zero, VectorMeasure.restrict_apply _ measurableSet_ball isClosed_frontier.measurableSet,
      isOpen_ball.frontier_eq, Set.sdiff_inter_self, VectorMeasure.empty]
  unfold IsEnergyMeasure
  refine ⟨fun ω E hE ↦ ?_, hmeasμ, fun f hf p hp ↦ ?_⟩
  · rw [ivmeasA_cube_zero, hμ]; exact ivmex_restrict_closure _ E hE
  · rw [ivmeasA_cube_zero, closure_ball _ (by norm_num)] at hf
    obtain ⟨F, hF, hFf⟩ := ivmex_extend hf
    have hFf' : ∀ x ∈ ball (0 : Vec d) (1 / 2), f x = F x := fun x hx ↦
      (hFf x (ball_subset_closedBall hx)).symm
    have hcore : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
        (matrixOperatorNorm (ivmeasC_A M ν ω F - ∫ᵛ x, F x ∂•μ ω) ^ p) ∂M.P.toMeasure)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
      rcases le_total 1 p with h1 | h1
      · exact core p h1 F hF
      · have := ivmex_tendsto_rpow_of_one (P := M.P.toMeasure)
          (G := fun (ν : {v : ℝ // 0 < v}) ω ↦ ENNReal.ofReal
            (matrixOperatorNorm (ivmeasC_A M ν ω F - ∫ᵛ x, F x ∂•μ ω)))
          (fun ν ↦ (ENNReal.measurable_ofReal.comp (ShellField.continuous_matrixOperatorNorm.measurable.comp
            ((ivmex_measurable_A M ν hF).sub (ivmex_measurable_integral hmeasμ hcar hF)))).aemeasurable)
          (by simpa only [Real.rpow_one] using core 1 le_rfl F hF) hp h1
        exact this.congr fun ν ↦ lintegral_congr fun ω ↦
          ENNReal.ofReal_rpow_of_nonneg (matrixOperatorNorm_nonneg _) hp.le
    refine hcore.congr fun ν ↦ lintegral_congr fun ω ↦ ?_
    change _ = ENNReal.ofReal (matrixOperatorNorm (ivmeasC_A M ν ω f - ∫ᵛ x, f x ∂•μ ω) ^ p)
    rw [ivmex_A_congr M ν ω hFf', ivmex_integral_congr (μ ω) measurableSet_ball (hcar ω) hFf']

end IntermittentField
