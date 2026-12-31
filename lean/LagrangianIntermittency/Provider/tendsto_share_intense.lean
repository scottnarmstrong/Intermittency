module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import LagrangianIntermittency.Frozen.Defs.dissipation
import IntermittentField.Frozen.tendsto_cell_uniform
import MatrixChaos.Frozen.exists_isSlBrownian
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.SecondOrder.Slopes.Data
import LagrangianIntermittency.Similarity.Share.Assemble
import LagrangianIntermittency.Similarity.Share.Cells
import LagrangianIntermittency.Similarity.Share.Law

/-! Proof of the theorem `LagrangianIntermittency.tendsto_share_intense`
(`sections/01-statements.tex:269-274`; `04-similarity.tex:118-123`).

`Y = D_Q[ξ]/σ̄_m = ξ·𝕐_Q ξ` is a continuous function of linear growth of `𝕐_Q`, so *The intermittent
field*'s `tendsto_cell_uniform` gives the convergence in law of `Y` (cells averaged by `cellAvg`) to
`e^{-λ}|F_λ ξ|²`, of law `lognormal (4bλ)` (`hasLaw_quad_brownianSL`), and the convergence of the
means; the Gaussian computations and the portmanteau step are in `Share/Gaussian`, `Share/Limit`,
`Share/Assemble`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency.Share
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

theorem tendsto_share_intense (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 < lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (z : ℝ) :
    let b : ℝ := 1 / (d + 2)
    let s : ℝ := Real.exp (-2 * b * lam - 2 * Real.sqrt (b * lam) * z)
    let Y : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun N y ω ↦
      dissipation (M N) (m N) (cube (latticePt (n N) y) (n N)) ξ ω / sigmaBar (M N) (m N)
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
        if s < Y N y ω then 1 else 0) ∂(M N).P.toMeasure) atTop
      (𝓝 (ENNReal.ofReal (cdf (gaussianReal 0 1) z))) ∧
    Tendsto (fun N ↦ (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
          if s < Y N y ω then Y N y ω else 0) ∂(M N).P.toMeasure) /
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦ Y N y ω)
          ∂(M N).P.toMeasure) atTop
      (𝓝 (ENNReal.ofReal (cdf (gaussianReal 0 1) (z + 2 * Real.sqrt (b * lam))))) := by
  intro b s Y
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Ω₀, _, P₀, G₀, hP₀, hG₀⟩ :=
    MatrixChaos.exists_isSlBrownian hd (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  have hcell := IntermittentField.tendsto_cell_uniform d hd cstar hcstar R γ hγ hγ0 M hM hRot m n
    (fun N ↦ by have := hn N; omega) hϱ lam hlam.le hlim Ω₀ P₀ G₀ hG₀
  obtain ⟨hmeas, hweak, hmom⟩ := hcell
  have hξ' : vecDot ξ ξ = 1 := by
    have := Book.Ch02.vecNorm_sq_eq_vecNormSq ξ
    rw [hξ, one_pow] at this
    exact this.symm
  have hlaw := hasLaw_quad_brownianSL hd hG₀ hξ' hlam
  generalize hvdef : (4 * (1 / ((d : ℝ) + 2) * lam)).toNNReal = v at hlaw
  have hbpos : 0 < b := by show 0 < 1 / ((d : ℝ) + 2); positivity
  have hvR : (v : ℝ) = 4 * (b * lam) := by
    rw [← hvdef, Real.coe_toNNReal _ (by positivity)]
  have hv : v ≠ 0 := by
    rw [← hvdef, Ne, Real.toNNReal_eq_zero, not_le]; positivity
  have hsq : √(v : ℝ) = 2 * √(b * lam) := by
    rw [hvR, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs : Real.exp (-(v : ℝ) / 2 - √(v : ℝ) * z) = s := by
    show _ = Real.exp (-2 * b * lam - 2 * Real.sqrt (b * lam) * z)
    rw [hsq, hvR]; congr 1; ring
  have hC : ∀ N, (cellIndex d (n N) (m N - 2)).Finite := fun N ↦
    finite_cellIndex_of_le (by have := hn N; omega)
  have hne : ∀ N, (cellIndex d (n N) (m N - 2)).Nonempty := fun N ↦
    ⟨0, SecondOrder.so_zero_mem_cellIndex _ _⟩
  have hYeq : ∀ N, ∀ y ∈ cellIndex d (n N) (m N - 2), ∀ ω, Y N y ω =
      vecDot ξ (matVecMul (energyTensor (M N) (m N) (cube (latticePt (n N) y) (n N)) ω) ξ) :=
    fun N y hy ω ↦ dissipation_div_sigmaBar_eq (M N) (hn N) hy ξ ω
  have hYmeas : ∀ N, ∀ y ∈ cellIndex d (n N) (m N - 2), AEMeasurable (Y N y) (M N).P.toMeasure :=
    fun N y hy ↦ ((measurable_quad ξ).comp_aemeasurable (hmeas N y hy)).congr
      (ae_of_all _ fun ω ↦ (hYeq N y hy ω).symm)
  have hmom1 := hmom _ (continuous_quad ξ) (quad_growth hξ)
  have hint : ∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N) (m N - 2),
      Integrable (Y N y) (M N).P.toMeasure := by
    filter_upwards [hmom1.1] with N hN y hy
    exact (hN y hy).congr (ae_of_all _ fun ω ↦ (hYeq N y hy ω).symm)
  have hcongr : ∀ (N : ℕ) (f : ℝ → ℝ) (ω : ℤ → ShellField d),
      cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ f (Y N y ω)) =
        cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ f (vecDot ξ (matVecMul (energyTensor (M N) (m N)
          (cube (latticePt (n N) y) (n N)) ω) ξ))) := fun N f ω ↦
    cellAvg_congr (f := fun y ↦ f (Y N y ω)) fun y hy ↦ by rw [hYeq N y hy ω]
  have hweak' : ∀ G : ℝ →ᵇ ℝ, Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2))
      (fun y ↦ G (Y N y ω)) ∂(M N).P.toMeasure) atTop (𝓝 (∫ x, G x ∂lognormal v)) := fun G ↦ by
    have h1 := hweak (G.compContinuous ⟨_, continuous_quad ξ⟩)
    rw [← hlaw.integral_comp G.continuous.aestronglyMeasurable]
    simp_rw [hcongr]
    exact h1
  have hmean : Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ Y N y ω)
      ∂(M N).P.toMeasure) atTop (𝓝 1) := by
    have e1 : ∫ ω, vecDot ξ (matVecMul (Real.exp (-lam) •
        ((MatrixChaos.brownianSL hG₀ lam.toNNReal ω).transpose *
          MatrixChaos.brownianSL hG₀ lam.toNNReal ω)) ξ) ∂P₀ = 1 :=
      (hlaw.integral_comp (f := fun x ↦ x) measurable_id'.aestronglyMeasurable).trans
        (lognormal_integral_id v).2
    have h3 := hmom1.2.2.congr fun N ↦ (integral_congr_ae (ae_of_all _ fun ω ↦
      (hcongr N (fun x ↦ x) ω).symm))
    rw [e1] at h3
    exact h3
  have key := tendsto_share_of_cellLaws (P := fun N ↦ (M N).P.toMeasure) hC hne (Y := Y) hYmeas
    (fun N y hy ω ↦ dissipation_div_sigmaBar_nonneg (M N) (m N) _ ξ ω) hv hweak' hint hmean z
  rw [hs, hsq] at key
  exact key

end

end LagrangianIntermittency.Provider
