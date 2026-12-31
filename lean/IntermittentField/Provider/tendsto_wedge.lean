module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MatrixChaos.Frozen.Defs.aK
public import MatrixChaos.Frozen.Defs.bK
public import MatrixChaos.Frozen.Defs.wedgeNorm
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Corollaries.Wedge.Basic
import IntermittentField.Corollaries.Wedge.CellAvg
import IntermittentField.Corollaries.Wedge.Limit
import MatrixChaos.Frozen.chatAExpK_eq
import MatrixChaos.Frozen.chatAExp_eq
import MatrixChaos.Frozen.exists_isSlBrownian
import MatrixChaos.Frozen.hasLaw_log_wedge_brownianSL
import IntermittentField.Frozen.tendsto_cell_uniform

/-! # Proof of `IntermittentField.tendsto_wedge`

Corollary 3.8(b) (wedges) at `ν > 0` (`sections/06-genealogy.tex:133`): `log w` and `w^p` are continuous
functions of `B`, the second of polynomial growth, so Corollary 3.7(a) applies; the limits are the law of
`log w(F_λ)` and `E[w(F_λ)^p] = exp(A_d^{(k)}(p) λ)` (Proposition 2.6 of MatrixChaos).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

theorem tendsto_wedge (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (k : ℕ) (hk : 1 ≤ k ∧ k ≤ d) (e : Fin k → Vec d)
    (he : ∀ a b, vecDot (e a) (e b) = if a = b then 1 else 0) :
    haveI : NeZero d := ⟨by omega⟩
    let w : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun N y ω ↦
      MatrixChaos.wedgeNorm fun a ↦ matVecMul (cubeMatrix (M N).nu_pos (m N) 0
        (cube (latticePt (n N) y) (n N)) ω) (e a)
    (∀ g : EReal →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2))
          (fun y ↦ g (ENNReal.log (ENNReal.ofReal (w N y ω)))) ∂(M N).P.toMeasure) atTop
        (𝓝 (∫ x, g (x : EReal)
          ∂gaussianReal (MatrixChaos.aK d k * lam) (MatrixChaos.bK d k * lam).toNNReal))) ∧
    ∀ p : ℝ, 0 ≤ p →
      Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2))
          fun y ↦ w N y ω ^ p) ∂(M N).P.toMeasure) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (k * (d - k) / (d - 1) * growthExponent d p * lam)))) := by
  have : NeZero d := ⟨by omega⟩
  intro w
  obtain ⟨Ω₀, _, P₀, G₀, hP, hG₀⟩ := MatrixChaos.exists_isSlBrownian hd
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨-, hbdd, hpoly⟩ := IntermittentField.tendsto_cell_uniform d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn
      hϱ lam hlam hlim
    Ω₀ P₀ G₀ hG₀
  have he' : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0 := he
  have hlam' : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ hlam
  have hcont : Continuous fun x : Mat d × Mat d ↦
      MatrixChaos.wedgeNorm fun a ↦ matVecMul x.1 (e a) :=
    (Corollaries.Wedge.continuous_wedgeNorm_mulVec e).comp continuous_fst
  refine ⟨fun g ↦ ?_, fun p hp ↦ ?_⟩
  · let f : C(Mat d × Mat d, EReal) := ⟨fun x ↦ ENNReal.log (ENNReal.ofReal
      (MatrixChaos.wedgeNorm fun a ↦ matVecMul x.1 (e a))), Corollaries.Wedge.continuous_log_ofReal.comp hcont⟩
    have h := hbdd (g.compContinuous f)
    have h2 := Corollaries.Wedge.integral_comp_log_wedge_brownianSL hd hG₀ hk.1 hk.2 he' lam.toNNReal g
    rw [hlam'] at h2
    rw [← h2]
    exact h
  · set W : Mat d × Mat d → ℝ := fun x ↦ MatrixChaos.wedgeNorm fun a ↦ matVecMul x.1 (e a) with hW
    have hW0 : ∀ x, 0 ≤ W x := fun x ↦ Real.sqrt_nonneg _
    have hg : Continuous fun x ↦ W x ^ p := hcont.rpow_const fun _ ↦ Or.inr hp
    have hgrowth : ∃ Cg q : ℝ, ∀ x, |W x ^ p| ≤ Cg * (1 + ‖x‖ ^ q) := by
      refine ⟨(d : ℝ) ^ ((k : ℝ) * p), (k : ℝ) * p, fun x ↦ ?_⟩
      have h1 : W x ≤ (d * ‖x.1‖) ^ k := Corollaries.Wedge.wedgeNorm_mulVec_le x.1 he'
      have h2 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
      calc |W x ^ p| = W x ^ p := abs_of_nonneg (Real.rpow_nonneg (hW0 x) _)
        _ ≤ ((d * ‖x.1‖) ^ k) ^ p := Real.rpow_le_rpow (hW0 x) h1 hp
        _ = (d : ℝ) ^ ((k : ℝ) * p) * ‖x.1‖ ^ ((k : ℝ) * p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity)
            (norm_nonneg _)]
        _ ≤ (d : ℝ) ^ ((k : ℝ) * p) * (1 + ‖x‖ ^ ((k : ℝ) * p)) := by
          gcongr
          exact (Real.rpow_le_rpow (norm_nonneg _) h2 (by positivity)).trans
            (le_add_of_nonneg_left zero_le_one)
    obtain ⟨hev, -, htend⟩ := hpoly _ hg hgrowth
    have hint := (MatrixChaos.hasLaw_log_wedge_brownianSL hd hG₀ hk.1 hk.2 he' lam.toNNReal).2 p
    have hexp : MatrixChaos.chatAExpK d k p * (lam.toNNReal : ℝ) =
        k * (d - k) / (d - 1) * growthExponent d p * lam := by
      rw [MatrixChaos.chatAExpK_eq hd hk.2, MatrixChaos.chatAExp_eq hd, hlam']
      simp only [growthExponent]
    have htend' : Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2))
        (fun y ↦ w N y ω ^ p) ∂(M N).P.toMeasure) atTop
        (𝓝 (Real.exp (k * (d - k) / (d - 1) * growthExponent d p * lam))) := by
      rw [← hexp, ← hint.2]
      exact htend
    refine ((ENNReal.continuous_ofReal.tendsto _).comp htend').congr' ?_
    filter_upwards [hev] with N hN
    have hI : Integrable (fun ω ↦ cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦ w N y ω ^ p)
        (M N).P.toMeasure :=
      Corollaries.Wedge.wedge_integrable_cellAvg (finite_cellIndex d _ _)
        (F := fun y ω ↦ w N y ω ^ p) fun y hy ↦ hN y hy
    exact ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun ω ↦
      Corollaries.Wedge.wedge_cellAvg_nonneg fun y ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _)

end

end IntermittentField.Provider
