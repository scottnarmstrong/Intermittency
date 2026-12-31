module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.brownianSL
import IntermittentField.Frozen.tendsto_cell_uniform
public import IntermittentField.Corollaries.LLN.Avg
import IntermittentField.Corollaries.LLN.Facts
import IntermittentField.Corollaries.LLN.Samp
import IntermittentField.Genealogy.Config.Glue
import AnomalousScaling.Fresh.Inner.Cells
import IntermittentField.Propagation.Step.Taylor

/-! # The cells of scale `m - 2` (Corollary 3.12(a), `06:154`)

When `n = m - 2` the average has one term and `λ = 0`: Corollary 3.7(a) for `|g - ḡ|²` gives the claim
(`lln_core_eq`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Corollaries.LLN

noncomputable section

theorem cellAvg_singleton {d : ℕ} (z : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ) :
    cellAvg ({z} : Set (Fin d → ℤ)) (fun y ↦ f y) = f z := by
  rw [cellAvg, finsum_unique, Nat.card_unique]
  simp

theorem cellAvg_of_eq_singleton {d : ℕ} {C : Set (Fin d → ℤ)} {z : Fin d → ℤ} (h : C = {z})
    (f : (Fin d → ℤ) → ℝ) : cellAvg C (fun y ↦ f y) = f z := by
  subst h
  exact cellAvg_singleton z f

/-- The polynomial bound of `(g - c)²`. -/
theorem growth_sq_sub {E : Type*} [NormedAddCommGroup E] {g : E → ℝ} {C q : ℝ} (c : ℝ)
    (h : ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ q)) :
    ∃ C' q' : ℝ, ∀ x, |(g x - c) ^ 2| ≤ C' * (1 + ‖x‖ ^ q') := by
  refine ⟨(|C| + |c|) ^ 2 * 2, 2 * q, fun x ↦ ?_⟩
  have h1 := abs_sub_le_growth c h x
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |g x - c| ^ 2 ≤ ((|C| + |c|) * (1 + ‖x‖ ^ q)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (|C| + |c|) ^ 2 * (1 + ‖x‖ ^ q) ^ 2 := by ring
    _ ≤ (|C| + |c|) ^ 2 * (2 * (1 + ‖x‖ ^ (2 * q))) :=
      mul_le_mul_of_nonneg_left (one_add_rpow_sq_le (norm_nonneg x) q) (sq_nonneg _)
    _ = (|C| + |c|) ^ 2 * 2 * (1 + ‖x‖ ^ (2 * q)) := by ring

/-- **The case `n = m - 2` of Corollary 3.12(a)** (`06:154`). -/
theorem lln_core_eq (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (heq : ∀ N, n N = m N - 2)
    (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (g : Mat d × Mat d → ℝ) (hg : Continuous g) (Cg q : ℝ)
    (hCg : ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) :
    haveI : NeZero d := ⟨by omega⟩
    Tendsto (fun N ↦ eLpNorm (fun ω ↦ cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦
          g (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω,
            energyTensor (M N) (m N) (cube (latticePt (n N) y) (n N)) ω)) -
          ∫ ω₀, g (MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀, Real.exp (-lam) •
            ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀).transpose *
              MatrixChaos.brownianSL hG₀ lam.toNNReal ω₀)) ∂P₀) 2 (M N).P.toMeasure)
        atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  have hlam0 : lam = 0 := tendsto_nhds_unique hlim
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun N ↦ by rw [heq N, height_sub_two])
  subst hlam0
  have hC : ∀ N, cellIndex d (n N) (m N - 2) = {0} := fun N ↦ by
    rw [heq N]; exact Fresh.cellIndex_self_eq_singleton d _
  have hS : ∀ (N : ℕ) (G : Mat d × Mat d → ℝ) ω,
      cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ G (cubeMatrix (M N).nu_pos (m N) 0
        (cube (latticePt (n N) y) (n N)) ω,
          energyTensor (M N) (m N) (cube (latticePt (n N) y) (n N)) ω)) =
        G (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) 0) (n N)) ω,
          energyTensor (M N) (m N) (cube (latticePt (n N) 0) (n N)) ω) :=
    fun N G ω ↦ cellAvg_of_eq_singleton (hC N) (fun y ↦ G (cubeMatrix (M N).nu_pos (m N) 0
        (cube (latticePt (n N) y) (n N)) ω,
          energyTensor (M N) (m N) (cube (latticePt (n N) y) (n N)) ω))
  have hY : ∀ᵐ ω ∂P₀, (MatrixChaos.brownianSL hG₀ (0 : ℝ).toNNReal ω, Real.exp (-(0 : ℝ)) •
      ((MatrixChaos.brownianSL hG₀ (0 : ℝ).toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ (0 : ℝ).toNNReal ω)) = ((1 : Mat d), (1 : Mat d)) := by
    filter_upwards [gnsplit_brownianSL_zero hG₀] with ω hω
    simp [hω]
  set c := ∫ ω₀, g (MatrixChaos.brownianSL hG₀ (0 : ℝ).toNNReal ω₀, Real.exp (-(0 : ℝ)) •
      ((MatrixChaos.brownianSL hG₀ (0 : ℝ).toNNReal ω₀).transpose *
        MatrixChaos.brownianSL hG₀ (0 : ℝ).toNNReal ω₀)) ∂P₀ with hc
  have hc1 : c = g (1, 1) := by
    rw [hc, integral_congr_ae (hY.mono fun ω h ↦ by rw [h])]
    simp
  obtain ⟨C', q', hC'⟩ := growth_sq_sub c hCg
  obtain ⟨hmeas, -, hpoly⟩ := IntermittentField.tendsto_cell_uniform d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn
      hϱ 0 hlam hlim Ω₀ P₀ G₀ hG₀
  obtain ⟨hev, -, htend⟩ := hpoly (fun x ↦ (g x - c) ^ 2) ((hg.sub continuous_const).pow 2) ⟨C', q', hC'⟩
  have h0 : ∫ ω, (g (MatrixChaos.brownianSL hG₀ (0 : ℝ).toNNReal ω, Real.exp (-(0 : ℝ)) •
      ((MatrixChaos.brownianSL hG₀ (0 : ℝ).toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ (0 : ℝ).toNNReal ω)) - c) ^ 2 ∂P₀ = 0 := by
    rw [integral_congr_ae (hY.mono fun ω h ↦ by rw [h, hc1, sub_self, zero_pow two_ne_zero])]
    simp
  beta_reduce at hev htend hmeas
  rw [h0] at htend
  have hz : ∀ N, (0 : Fin d → ℤ) ∈ cellIndex d (n N) (m N - 2) := fun N ↦ by rw [hC N]; rfl
  refine tendsto_eLpNorm_two (Eventually.of_forall fun N ↦ ?_) ?_ ?_
  · simp only [hS N g]
    exact ((hg.measurable.comp_aemeasurable (hmeas N 0 (hz N))).sub_const c).aestronglyMeasurable
  · filter_upwards [hev] with N hN
    simp only [hS N g]
    exact hN 0 (hz N)
  · refine htend.congr fun N ↦ ?_
    simp only [hS N fun x ↦ (g x - c) ^ 2, hS N g]

end

end IntermittentField.Corollaries.LLN
