module

public import IntermittentField.Signed.Ninth.Defs
public import IntermittentField.Frozen.inviscidSolution_sobolev
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Prelim.Pullback.Solution
import IntermittentField.Inviscid.Cells.Mean
import IntermittentField.Signed.Lift.Local
import IntermittentField.Signed.NinthId.Grad
import IntermittentField.Signed.NinthId.Sel
import IntermittentField.Signed.NinthId.Zero

/-!
# `T_{A_*} e ∈ H^{-γ/2}` iff `u⁰₀[e]` is constant on `A_*`

`sections/07-inviscid.tex:297-300`. A.s. `T = ∇u⁰₀[e]` on tests supported in `A_*` (`cnid_grad`), so if
`‖T‖_{H^{-γ/2}} < ∞` and `u⁰₀[e]` is not constant on `A_*`, then `e_j u⁰₀[e] ∈ H^{1-γ/2}_loc(A_*)`
(`sglift_memLocalSobolev`), against `inviscidSolution_sobolev`; and a constant `u⁰₀[e]` gives `T = 0`
(`cnid_zero_of_const`).
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField

/-- **The dichotomy** (`01-statements.tex:213-215`, `07:297-300`): for `γ ≤ γ_A`, a rotation-invariant shell model,
`e ≠ 0` and a limit `T` of `cnlim_IsLimit`, almost surely `‖T‖_{H^{-γ/2}} < ∞` iff `u⁰₀[e]` is constant on `A_*`. -/
theorem cnproof_top_iff (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e : Vec d, e ≠ 0 → ∀ (T : (ℤ → ShellField d) → CnTest d → ℝ) (s p : ℝ), 0 < p →
      cnlim_IsLimit M e T s p →
      ∀ᵐ ω ∂M.P.toMeasure, MatrixChaos.sobolevNegNorm (γ / 2) (T ω) < ⊤ ↔
        ∃ a : ℝ, ∀ x ∈ cube (0 : Vec d) (-2), inviscidSolution 0 e ω x = a := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, hgrad⟩ := cnid_grad d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, hzero⟩ := cnid_zero_of_const d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, hsel⟩ := cnid_selection d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, hsob⟩ := inviscidSolution_sobolev d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄), fun γ hγ hle M hM hrot e he T s p hp hT ↦ ?_⟩
  have h1 : γ ≤ γ₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : γ ≤ γ₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : γ ≤ γ₃ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : γ ≤ γ₄ := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [hgrad γ hγ h1 M hM hrot e T s p hp hT, hzero γ hγ h2 M hM hrot e T s p hp hT,
    hsel γ hγ h3 M hM hrot, hsob γ hγ h4 M hM hrot] with ω hg hz hs hso
  refine ⟨fun hlt ↦ ?_, fun hc ↦ by simp [hz hc, MatrixChaos.sobolevNegNorm]⟩
  by_contra hnc
  obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := Function.ne_iff.1 he
  have hD := cube_isDomain (d := d) 0 (-2)
  let V : TopologicalSpace.Opens (Vec d) := ⟨cube 0 (-2), hD.1⟩
  have hsc : inviscidSolution 0 (e j • e) ω = e j • inviscidSolution 0 e ω := by
    rw [hs.2, hs.2 e]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]
  have hcont : Continuous (inviscidSolution 0 e ω) := (hs.1 e).1
  have hVc : IsConnected (V : Set (Vec d)) :=
    (isOpenBoundedConvexDomain_cube_zero (d := d) (-2)).convex.isConnected hD.2.2
  refine (hso 0 (e j • e)).2 V (ivcells_cube_two_subset) hVc ?_ ?_
  · rintro ⟨a, ha⟩
    refine hnc ⟨a / e j, fun x hx ↦ ?_⟩
    have := ha x hx
    rw [hsc] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    field_simp
    linarith
  · rw [hsc]
    refine sglift_memLocalSobolev (half_pos hγ) (j := fun _ ↦ j) (hT.1 ω) hlt.ne V ?_ ?_ ?_
    · obtain ⟨C, hC⟩ := hD.2.1.isCompact_closure.exists_bound_of_continuousOn
        ((continuous_const.mul hcont (f := fun _ : Vec d ↦ e j)).continuousOn)
      exact ⟨C, fun y hy ↦ by simpa using hC y (subset_closure hy)⟩
    · exact ((continuous_const.smul hcont).aestronglyMeasurable).restrict
    · intro i φ hφ
      rw [hg i j φ hφ, ← integral_const_mul]
      simp only [Pi.smul_apply, smul_eq_mul, neg_inj]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)

end IntermittentField
