module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.testMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import MatrixChaos.Composition.Cocycle.Det
import MatrixChaos.Composition.Signed.Ibp.Bridge
import MatrixChaos.Composition.Signed.Ibp.Flow

/-! Proof of `MatrixChaos.funPairing_compE_eq_neg_integral` (Proposition 3.4(i)): integration by parts
(`Composition.Signed.Ibp.Basic`), the change of variables `x = φ_{0,t}(y)` with `det Dφ = 1`
(`Composition.Cocycle.Det`) and the divergence-free case (`Composition.Signed.Ibp.Bridge`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Proposition 3.4(i), (e.comp.ibp): almost surely, for all `t ≥ 0` and
`Φ ∈ C_c^∞(ℝ^d; ℝ^{d×d})`, `⟨Φ, M^comp_t⟩ = -∫ (div Φ)(φ_{0,t}(y)) · y dy`; in particular
`∫ v(x) · (E_t(x) e) dx = 0` for every `e ∈ ℝ^d` and every divergence-free
`v ∈ C_c^∞(ℝ^d; ℝ^d)`. -/
theorem funPairing_compE_eq_neg_integral (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {γ : ℝ} (_hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) :
    ∀ᵐ ω ∂P,
      (∀ (t : ℝ≥0)
        (Φ : Fin d → Fin d →
          TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤),
        funPairing (testMatrix Φ) (compE φ 0 t ω) =
          -∫ y, ∑ j, (jacobian (fun z i => Φ i j z) (φ 0 t ω y)).trace * y j) ∧
      ∀ (t : ℝ≥0) (e : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v → (∀ x, (jacobian v x).trace = 0) →
          ∫ x, v x ⬝ᵥ (compE φ 0 t ω x *ᵥ e) = 0 := by
  filter_upwards [det_jacobian_compFlow_eq_one hd hQ hW (continuous_const (y := γ)) hφ] with ω hω
  refine ⟨fun t Φ => ?_, fun t e v hv hvc hdiv => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hφ.diffeo 0 t bot_le ω
    exact integral_frob_jacobian_invFun h1 h2 h3 (hω 0 t bot_le)
      (fun i j => (Φ i j).contDiff.of_le (by simp)) fun i j => (Φ i j).hasCompactSupport
  · obtain ⟨-, -, h3⟩ := hφ.diffeo 0 t bot_le ω
    exact integral_dotProduct_jacobian_transpose_eq_zero ((PiLp.contDiff_ofLp (𝕜 := ℝ) ..).comp h3)
      (hv.of_le (by simp)) hvc hdiv e

end MatrixChaos.Provider
