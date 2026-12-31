module

public import MatrixChaos.Composition.Law.Position.JacSchemes
public import MatrixChaos.Composition.Law.Position.Laws
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.TendstoInL2
import MatrixChaos.Common.Euler.Moments.Limit

/-! # Means of the inverse flow and of `E` (Proposition 3.3(iii), last sentence)

`E[Y_t(x)] = x` and `E[E_t(x)] = Id`, given the backward `L²` convergence of
`tendsto_compEulerBack` (hypotheses `hback`, `hbackJ`): the means pass to the limit from the exact
discrete laws (position) and the exact discrete means (Jacobian).
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped NNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- `E[Y_t(x)] = x`. -/
theorem integral_compInvFlow_of_tendsto (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (h0 : Q 0 = compSigma0Sq Q • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      0 < compSigma0Sq Q) {γ : ℝ} (hγ : 0 < γ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d))
    (hback : MemLp (fun ω => compInvFlow φ 0 t ω x) 2 P ∧
      Tendsto (fun n : ℕ => eLpNorm
        (fun ω => compEulerBack W (fun _ => γ) 0 t (2 ^ n) ω x - compInvFlow φ 0 t ω x) 2 P)
        atTop (𝓝 0)) :
    Integrable (fun ω => compInvFlow φ 0 t ω x) P ∧ ∫ ω, compInvFlow φ 0 t ω x ∂P = x := by
  have hi : Integrable (fun ω => compInvFlow φ 0 t ω x) P := hback.1.integrable one_le_two
  refine ⟨hi, ?_⟩
  have h := integral_eq_zero_of_hasLaw_stdGaussian_map
    (hasLaw_compInvFlow_sub_of_tendsto (φ := φ) hd hQ hW h0 hγ (show (0 : ℝ≥0) ≤ t from bot_le) x hback)
  rwa [integral_sub hi (integrable_const x), integral_const, probReal_univ, one_smul, sub_eq_zero]
    at h

/-- `E[E_t(x)] = Id`. -/
theorem matrixIntegral_compE_of_tendsto (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {γ : ℝ} (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d))
    (hback : TendstoInL2 P (fun (n : ℕ) ω => (jacobian (fun y =>
      (compEulerBack W (fun _ => γ) 0 t (2 ^ n) ω y : Fin d → ℝ)) x)ᵀ) atTop
      (fun ω => compE φ 0 t ω x)) :
    (∀ i j, Integrable (fun ω => compE φ 0 t ω x i j) P) ∧
      matrixIntegral P (fun ω => compE φ 0 t ω x) = 1 := by
  set A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω => (jacobian (fun y =>
      (compEulerBack W (fun _ => γ) 0 t (2 ^ n) ω y : Fin d → ℝ)) x)ᵀ with hA
  have hAe (n : ℕ) (ω : Ω) (i j : Fin d) : A n ω i j =
      jacEntry j i (fderiv ℝ (compEulerBack W (fun _ => γ) 0 t (2 ^ n) ω) x) := by
    simp [hA, jacobian_eq_toMatrix_fderiv, LinearMap.toMatrix_apply, jacEntry]
  have hAi (n : ℕ) (i j : Fin d) : Integrable (fun ω => A n ω i j) P ∧
      ∫ ω, A n ω i j ∂P = if i = j then 1 else 0 := by
    simp only [hAe]
    have := hW.integral_jacEntry_compEulerBack hd hQ (γ := γ) (show (0 : ℝ≥0) ≤ t from bot_le)
      (N := 2 ^ n) (by positivity) x j i
    simpa only [eq_comm] using this
  have hmem : ∀ᶠ n in atTop, ∀ i j, MemLp (fun ω => A n ω i j) 2 P := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    filter_upwards [(hback.2 i j).eventually_lt_const (ENNReal.zero_lt_top)] with n hn
    have h := (show MemLp (fun ω => A n ω i j - compE φ 0 t ω x i j) 2 P from hn).add (hback.1 i j)
    have e : ((fun ω => A n ω i j - compE φ 0 t ω x i j) + fun ω => compE φ 0 t ω x i j) =
        fun ω => A n ω i j := by
      funext ω
      simp
    rwa [e] at h
  refine ⟨fun i j => (hback.1 i j).integrable one_le_two, ?_⟩
  refine tendsto_nhds_unique (hback.tendsto_matrixIntegral hmem) (tendsto_const_nhds.congr fun n => ?_)
  ext i j
  simp [matrixIntegral, (hAi n i j).2, Matrix.one_apply]

end MatrixChaos
