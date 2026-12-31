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
public import IntermittentField.Corollaries.DissPair.Avg
public import MatrixChaos.Frozen.Defs.bK
import IntermittentField.Corollaries.DissPair.Limit
import IntermittentField.Corollaries.DissPair.Poly
import MatrixChaos.Frozen.exists_isSlBrownian

/-! # The limits of the fourth moments of the normalized dissipation, from Corollary 3.7(a) -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `e^{-λ} |𝔹_Q e|²` for the cell `Q = 3^k y + □_k` of `□_m`. -/
@[expose] def dpairW [NeZero d] (M : ABKModel d) (m k : ℤ) (lam : ℝ) (e : Vec d)
    (y : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ :=
  Real.exp (-lam) * vecNormSq (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt k y) k) ω) e)

/-- One cell: `E ⨍_P (e^{-λ}|𝔹_P e|²)² → e^{4bλ}` (Corollary 3.7(a) and `E|F_λ e|⁴`). -/
theorem dpair_cell_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    haveI : NeZero d := ⟨by omega⟩
    (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N) (m N - 2),
      Integrable (fun ω ↦ dpairW (M N) (m N) (n N) lam e y ω ^ 2) (M N).P.toMeasure) ∧
    Tendsto (fun N ↦ cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
      ∫ ω, dpairW (M N) (m N) (n N) lam e y.1 ω ^ 2 ∂(M N).P.toMeasure) atTop
      (𝓝 (Real.exp (4 * MatrixChaos.bK d 1 * lam))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Ω₀, _, P₀, G₀, hP₀, hG₀⟩ := MatrixChaos.exists_isSlBrownian hd (σS2 := 1 / 2)
    (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨-, -, h3⟩ := IntermittentField.tendsto_cell_uniform d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ lam
      hlam hlim Ω₀ P₀ G₀ hG₀
  have hE : 0 < Real.exp (-lam) := Real.exp_pos _
  let g : Mat d × Mat d → ℝ := fun x ↦ (Real.exp (-lam) * vecNormSq (matVecMul x.1 e)) ^ 2
  have hcont : Continuous g :=
    (continuous_const.mul ((dpair_continuous_vecNormSq e).comp continuous_fst)).pow 2
  have hpoly : ∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q) := by
    refine dpair_poly_of_le (A := 0) (B := (Real.exp (-lam) * (d ^ 3 * ‖e‖ ^ 2)) ^ 2) le_rfl
      (by positivity) fun x ↦ ?_
    have h1 := dpair_abs_vecNormSq_le x.1 e
    have h2 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
    have h3 : |vecNormSq (matVecMul x.1 e)| ≤ d ^ 3 * ‖e‖ ^ 2 * ‖x‖ ^ 2 :=
      h1.trans (by gcongr)
    have h4 : |Real.exp (-lam) * vecNormSq (matVecMul x.1 e)| ≤
        Real.exp (-lam) * (d ^ 3 * ‖e‖ ^ 2) * ‖x‖ ^ 2 := by
      rw [abs_mul, abs_of_pos hE, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using h3) hE.le
    calc |g x| = |Real.exp (-lam) * vecNormSq (matVecMul x.1 e)| ^ 2 := by
          simp only [g]; rw [abs_of_nonneg (sq_nonneg _), sq_abs]
      _ ≤ (Real.exp (-lam) * (d ^ 3 * ‖e‖ ^ 2) * ‖x‖ ^ 2) ^ 2 := by gcongr
      _ = 0 * ‖x‖ ^ 2 + (Real.exp (-lam) * (d ^ 3 * ‖e‖ ^ 2)) ^ 2 * ‖x‖ ^ 4 := by ring
  obtain ⟨hint, -, htend⟩ := h3 g hcont hpoly
  refine ⟨hint.mono fun N h y hy ↦ h y hy, ?_⟩
  have hv := dpair_integral_energy_sq hd hG₀ he hlam
  rw [← hv]
  refine htend.congr' (hint.mono fun N h ↦ ?_)
  exact dpair_integral_cellAvg (finite_cellIndex d (n N) (m N - 2))
    (fun y ω ↦ dpairW (M N) (m N) (n N) lam e y.1 ω ^ 2) fun y ↦ h y.1 y.2

end

end IntermittentField
