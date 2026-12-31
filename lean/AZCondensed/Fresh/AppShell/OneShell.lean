module

public import AZCondensed.Fresh.AppShell.Centring
public import AZCondensed.Fresh.AppShell.Increment
public import AZCondensed.Fresh.AppShell.NestedScaling

/-! Assemble the assertions of the one-shell lemma with a common constant. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

/-- Lemma 4.2. The weak equation, centring, spatial scaling, and the interior moment bounds for a
single shell hold with a common constant depending only on dimension. -/
theorem one_shell_tensor_spec :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m k : ℤ), k ≤ m →
    (∀ j : ShellField d,
      Continuous (oneShellTensorAt z m j) ∧
      (∀ᵐ x ∂volume.restrict (cube z m),
        ∀ hx : x ∈ cube z m, oneShellTensorAt z m j ⟨x, hx⟩ = oneShellTensor z m j x)) ∧
    (∀ x : cube z m,
      Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j x) ∧
      Integrable (fun ω ↦ oneShellTensorAt z m (ω k) x) M.P.toMeasure ∧
      (∫ ω, oneShellTensorAt z m (ω k) x ∂M.P.toMeasure) = 0) ∧
    (∀ (ω : ℤ → ShellField d) (e : Vec d) (ψ : ZeroTraceSobolev (cube z m)),
      (∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
        (matVecMul (oneShellTensor z m (ω k) x) e)) =
      -(∫ x in cube z m, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient ψ) x)
        (matVecMul (ω k x) e))) ∧
    Measure.map (fun ω : ℤ → ShellField d ↦ fun x : cube z m ↦
        (3 : ℝ) ^ (-γ * k) • oneShellTensorAt z m (ω k) x) M.P.toMeasure =
      Measure.map (fun ω : ℤ → ShellField d ↦ fun x : cube z m ↦
        oneShellTensorAt ((3 : ℝ) ^ (-k) • z) (m - k) (ω 0)
          ⟨(3 : ℝ) ^ (-k) • x.1, zpow_smul_mem_cube z m k x⟩) M.P.toMeasure ∧
    (∀ x : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      ∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (oneShellTensorAt z m (ω k) x))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k))) ∧
    (∀ x y : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (y.1 - a)) →
      ∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm
        (oneShellTensorAt z m (ω k) x - oneShellTensorAt z m (ω k) y))
        (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) * (3 : ℝ) ^ (-k) *
          Book.Ch02.vecNorm (x.1 - y.1))) ∧
    (∀ x : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      ∀ (N : ℤ) (hQ : cube z m ⊆ cube (0 : Vec d) N) (q : ℝ), 1 ≤ q →
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm
        (oneShellTensorAt 0 N (ω k) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (ω k) x))
        (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) *
          (3 : ℝ) ^ (-(d : ℝ) * ((m : ℝ) - k) / 2))) := by
  obtain ⟨A, hA, ha⟩ := eLpNorm_one_shell_tensor_le (d := d)
  obtain ⟨B, hB, hb⟩ := eLpNorm_one_shell_tensor_sub_le (d := d)
  obtain ⟨D, hD, hd⟩ := eLpNorm_one_shell_tensor_nested_sub_le (d := d)
  refine ⟨max A (max B D), hA.trans_le (le_max_left _ _), ?_⟩
  intro γ cstar M hM hR z m k hkm
  refine ⟨one_shell_tensor_at_continuous_ae_eq z m,
    one_shell_tensor_at_centered_measurable M γ cstar hM z m k hkm,
    fun w e ψ ↦ one_shell_tensor_weak z m (w k) e ψ,
    one_shell_tensor_scaling M γ cstar hM z m k, ?_, ?_, ?_⟩
  · intro x hx q hq
    exact (ha γ cstar M hM hR z m k hkm x hx q hq).2.trans
      (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  · intro x y hx hy q hq
    exact (hb γ cstar M hM hR z m k hkm x y hx hy q hq).2.trans
      (ENNReal.ofReal_le_ofReal (by
        gcongr
        all_goals first | exact Book.Ch02.vecNorm_nonneg _ | exact (le_max_left B D).trans (le_max_right A _)))
  · intro x hx N hQ q hq
    exact (hd γ cstar M hM hR z m k hkm x hx N hQ q hq).2.trans
      (ENNReal.ofReal_le_ofReal (by gcongr; exact (le_max_right B D).trans (le_max_right A _)))

end AZCondensed
