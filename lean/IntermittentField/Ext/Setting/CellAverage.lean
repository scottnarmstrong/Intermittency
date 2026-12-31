module

public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import MatrixChaos.Frozen.Defs.brownianSL
import IntermittentField.Ext.Setting.Height
import IntermittentField.Frozen.tendsto_cellAvg_L2
import IntermittentField.Ceiling.Basic.Molecular
import Mathlib.Analysis.SpecificLimits.Basic
import MatrixChaos.Frozen.exists_isSlBrownian
import MatrixChaos.Frozen.identDistrib_brownianSL

/-! # Uniform central-ninth averages at a prescribed depth

Corollary 3.12(a) of *The intermittent field*, applied by contradiction as in *The multifractal
structure* (05-dimension.tex:221 and 09-thin.tex:78).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Filter Topology
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Setting

variable {d : ℕ}

/-- The trace power used in the dimension argument is an admissible test for Corollary 3.12(a). -/
theorem continuous_poly_trace_pos_rpow {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    Continuous (fun x : Mat d × Mat d ↦ (max (Matrix.trace x.2) 0) ^ q) ∧
    ∃ C p : ℝ, ∀ x : Mat d × Mat d, |(max (Matrix.trace x.2) 0) ^ q| ≤ C * (1 + ‖x‖ ^ p) := by
  constructor
  · have htr : Continuous (fun x : Mat d × Mat d ↦ Matrix.trace x.2) := by
      unfold Matrix.trace
      exact continuous_finsetSum _ (fun i _ ↦ (continuous_apply i).comp
        ((continuous_apply i).comp continuous_snd))
    exact (htr.max continuous_const).rpow_const (fun _ ↦ Or.inr hq.le)
  · refine ⟨max 1 (d : ℝ), 1, fun x ↦ ?_⟩
    have htr : Matrix.trace x.2 ≤ (d : ℝ) * ‖x‖ := by
      unfold Matrix.trace
      calc
        _ ≤ ∑ _i : Fin d, ‖x‖ := Finset.sum_le_sum fun i _ ↦
          (le_abs_self _).trans ((norm_le_pi_norm (x.2 i) i).trans
            ((norm_le_pi_norm x.2 i).trans (norm_snd_le x)))
        _ = _ := by simp
    have hmax : max (Matrix.trace x.2) 0 ≤ (d : ℝ) * ‖x‖ :=
      max_le htr (by positivity)
    rw [abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _), Real.rpow_one]
    by_cases h : max (Matrix.trace x.2) 0 ≤ 1
    · calc
        _ ≤ 1 := Real.rpow_le_one (le_max_right _ _) h hq.le
        _ ≤ _ := by
          have hC : (1 : ℝ) ≤ max 1 (d : ℝ) := le_max_left _ _
          exact hC.trans (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg x]))
    · calc
        _ ≤ max (Matrix.trace x.2) 0 := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hq₁.le
        _ ≤ (d : ℝ) * ‖x‖ := hmax
        _ ≤ _ := mul_le_mul (le_max_right _ _) (by linarith) (norm_nonneg _) (by positivity)

private theorem cellAvg_L2_near_depth_fixed_brownian (hd : 2 ≤ d) {cstar lam : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hlam : 0 ≤ lam)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Mat d} (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (g : Mat d × Mat d → ℝ) (hg : Continuous g)
    (hpoly : ∃ C q : ℝ, ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ q)) :
    haveI : NeZero d := ⟨by omega⟩
    let a := fun ω ↦ g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω, Real.exp (-lam) •
      ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ lam.toNNReal ω))
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (γ : ℝ) (M : ABKModel d) (m n : ℤ),
        0 < γ → γ ≤ δ → IsShellModel M γ cstar → IsRotationInvariant M →
        n ≤ m - 2 → molecularRatio M.nu γ cstar (n + 2) ≤ δ →
        |γ * ((m : ℝ) - n - 2) * Real.log 3 - lam| ≤ δ →
        Integrable a P₀ ∧
        eLpNorm (fun ω ↦ cellAvg (cellIndex d n (m - 2)) (fun y ↦
          g (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω,
            energyTensor M m (cube (latticePt n y) n) ω)) - ∫ ω₀, a ω₀ ∂P₀) 2 M.P.toMeasure < ε := by
  classical
  dsimp only
  intro ε hε
  by_contra! hbad
  let b := fun N : ℕ ↦ 1 / ((N : ℝ) + 1)
  have hb : ∀ N, 0 < b N ∧ b N ≤ 1 := fun N ↦
    ⟨by dsimp [b]; positivity, (div_le_one (by positivity)).2 (by simp)⟩
  have hb₀ : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose γ M m n hγ hγb hM hRot hn hρ ht hfail using fun N ↦ hbad (b N) (hb N).1 (hb N).2
  have hγ₀ : Tendsto γ atTop (𝓝 0) := squeeze_zero (fun N ↦ (hγ N).le) hγb hb₀
  have hρ₀ := squeeze_zero (fun N ↦ molecularRatio_nonneg (M N).nu (hγ N) hcstar.1 (n N + 2)) hρ hb₀
  have ht₀ : Tendsto (fun N ↦ γ N * ((m N : ℝ) - n N - 2) * Real.log 3) atTop (𝓝 lam) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) ?_ hb₀)
    simpa only [Real.dist_eq] using ht
  have hlim := tendsto_height_of_molecularRatio_add_two hcstar (fun N ↦ (M N).nu_pos.le)
    hγ hγ₀ hn hρ₀ ht₀
  obtain ⟨hi, hconv⟩ := tendsto_cellAvg_L2 d hd cstar hcstar 1 γ hγ hγ₀ M hM hRot m n hn
    (fun N ↦ (hρ N).trans (hb N).2) lam hlam hlim Ω₀ P₀ G₀ hG₀ g hg hpoly
  have he := hconv.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := he.exists
  exact (not_lt_of_ge (hfail N hi)) hN


/-- Uniform L² accuracy when intensity, molecular ratio and depth error all tend to zero.
The tolerance is independent of the model, scales and Brownian realization. -/
theorem exists_cellAvg_L2_near_depth (hd : 2 ≤ d) {cstar lam : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hlam : 0 ≤ lam)
    (g : Mat d × Mat d → ℝ) (hg : Continuous g)
    (hpoly : ∃ C q : ℝ, ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ q))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let a := fun ω ↦ g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω, Real.exp (-lam) •
        ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω).transpose *
          MatrixChaos.brownianSL hG₀ lam.toNNReal ω))
      ∀ (γ : ℝ) (M : ABKModel d) (m n : ℤ),
        0 < γ → γ ≤ δ → IsShellModel M γ cstar → IsRotationInvariant M →
        n ≤ m - 2 → molecularRatio M.nu γ cstar (n + 2) ≤ δ →
        |γ * ((m : ℝ) - n - 2) * Real.log 3 - lam| ≤ δ →
        Integrable a P₀ ∧
        eLpNorm (fun ω ↦ cellAvg (cellIndex d n (m - 2)) (fun y ↦
          g (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω,
            energyTensor M m (cube (latticePt n y) n) ω)) - ∫ ω₀, a ω₀ ∂P₀) 2 M.P.toMeasure < ε := by
  obtain ⟨Ω, _, P, G, _, hG⟩ := MatrixChaos.exists_isSlBrownian hd
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨δ, hδ, hδ₁, h⟩ :=
    cellAvg_L2_near_depth_fixed_brownian hd hcstar hlam hG g hg hpoly ε hε
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro Ω₀ _ P₀ _ G₀ hG₀ a γ M m n hγ hγδ hM hRot hn hρ ht
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let f : Mat d → ℝ := fun B ↦ g (B, Real.exp (-lam) • (B.transpose * B))
  have hf : Measurable f := by
    apply hg.measurable.comp
    fun_prop
  have hdist : IdentDistrib (fun ω ↦ f (MatrixChaos.brownianSL hG lam.toNNReal ω)) a P P₀ :=
    (MatrixChaos.identDistrib_brownianSL hG hG₀ (fun _ : Fin 1 ↦ lam.toNNReal)).comp
      (hf.comp (measurable_pi_apply 0))
  obtain ⟨hi, hlt⟩ := h γ M m n hγ hγδ hM hRot hn hρ ht
  exact ⟨hdist.integrable_iff.mp hi, by rw [← hdist.integral_eq]; exact hlt⟩

end IntermittentField.Setting
