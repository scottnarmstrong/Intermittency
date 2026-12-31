module

public import IntermittentField.Signed.NinthId.Subseq
public import IntermittentField.Signed.NinthId.Sel
public import IntermittentField.Signed.NinthId.Pairing

/-!
# Identification of `T_{A_*} e`: `T = ∇u⁰_0[e]` on tests supported in `A_*`

`sections/07-inviscid.tex:297-299`. Almost surely, for every limit `T` (`cnlim_IsLimit`) and every test function `φ`
supported in `A_*`: `T(φ e_j ⊗ e_i) = -e_j ∫ u⁰_0[e] ∂_i φ`, that is `T = ∇u⁰_0[e] e_jᵀ` in `A_*`. No surface integral
appears: the test is supported in the open cube. The proof combines `cnid_ae_eq` (the limit along a subsequence), the
integration by parts at positive viscosity and the uniform convergence of `u^ν_0[e_k]` (`sgrep_tendsto`), and the
linearity of `u⁰_0` in `ξ`.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

/-- **`T = ∇u⁰_0[e]` on tests supported in `A_*`** (07:297-299): for `γ ≤ γ_A`, a rotation-invariant shell
model, every `e` and every limit `T` of `cnlim_IsLimit` (any `s`, any `p > 0`), almost surely for all
`i, j` and all test functions `φ` with `tsupport φ ⊆ A_*`:
`T (φ on the entry (i, j)) = -e_j ∫ u⁰_0[e] ∂_i φ`. -/
theorem cnid_grad (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e : Vec d, ∀ (T : (ℤ → ShellField d) → CnTest d → ℝ) (s p : ℝ), 0 < p → cnlim_IsLimit M e T s p →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (i j : Fin d) (φ : TF d),
        tsupport φ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2) →
          T ω (Pi.single i (Pi.single j φ)) =
            -(e j * ∫ x : EuclideanSpace ℝ (Fin d), inviscidSolution 0 e ω (WithLp.ofLp x) *
              fderiv ℝ (fun y ↦ φ y) x (EuclideanSpace.single i 1)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, hsel⟩ := cnid_selection d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e T s p hp hT ↦ ?_⟩
  obtain ⟨ν, hν, hae⟩ := cnid_ae_eq M e hp hT
  filter_upwards [hae, hsel γ hγ hle M hM hrot] with ω hω hsel' i j φ hφ
  obtain ⟨hlim, hlin⟩ := hsel'
  have h1 := (sgrep_tendsto ω (fun k ↦ hlim (Pi.single k 1)) (cnid_testMatrix e i j φ)).comp
    (tendsto_comap_iff.2 hν)
  rw [cnid_signedGradientPairing_eq e ω hlin i j hφ] at h1
  refine tendsto_nhds_unique (hω (Pi.single i (Pi.single j φ))) (h1.congr fun k ↦ ?_)
  exact (cnid_L_eq_funPairing e (ν k) ω i j hφ).symm

end IntermittentField
