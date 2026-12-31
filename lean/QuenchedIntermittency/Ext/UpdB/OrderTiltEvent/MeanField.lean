module

public import AnomalousScaling.Prelim.Pullback.Environment
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Shells
import AnomalousScaling.Fresh.Shell.Matrix
import AnomalousScaling.SecondOrder.Slopes.Translate
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Field

/-! # The mean fields and the centre of the tilted law

Section 11, Step 6. The mean of the shell `k` under the tilted law is the shell field
`𝐅_k(x) = 3^{γk} 𝐟(3^{-k}(x - x₀))` for `k ∈ I` and zero for `k ∉ I`. The translation of the
environment by `x₀` turns the tilt centred at `x₀` into the tilt centred at zero.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.SecondOrder
open AnomalousScaling.Root QuenchedIntermittency.OrderTilt

namespace QuenchedIntermittency.OrderTiltEvent

/-- A measure-preserving map transports the exponential tilts. -/
theorem map_tilted_comp_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Ω}
    (hN : Measurable N) (hP : P.map N = P) {φ : Ω → ℝ} (hφ : Measurable φ) :
    (P.tilted fun ω ↦ φ (N ω)).map N = P.tilted φ := by
  refine Measure.ext fun A hA ↦ ?_
  have h1 : ∫ ω, Real.exp (φ ω) ∂P = ∫ ω, Real.exp (φ (N ω)) ∂P := by
    conv_lhs => rw [← hP]
    exact integral_map hN.aemeasurable hφ.exp.aestronglyMeasurable
  rw [Measure.map_apply hN hA, tilted_apply' _ _ (hN hA), tilted_apply' _ _ hA, h1]
  refine (setLIntegral_map hA (hφ.exp.div_const _).ennreal_ofReal hN).symm.trans ?_
  rw [hP]

variable {d : ℕ}

/-- The field `x ↦ 3^{γk} f(3^{-k}(x - x₀))`. -/
@[expose] noncomputable def scaledField (γ : ℝ) (k : ℤ) (x₀ : Vec d) (f : ShellField d) :
    ShellField d :=
  ShellField.translate (-x₀) (ShellField.rescale ((3 : ℝ) ^ (γ * (k : ℝ))) ((3 : ℝ) ^ k)⁻¹ f)

theorem scaledField_apply (γ : ℝ) (k : ℤ) (x₀ : Vec d) (f : ShellField d) (x : Vec d) :
    scaledField γ k x₀ f x = (3 : ℝ) ^ (γ * (k : ℝ)) • f (((3 : ℝ) ^ k)⁻¹ • (x - x₀)) := by
  rw [sub_eq_add_neg]
  rfl

variable [NeZero d]

/-- **The mean fields of the tilted law.** There is one profile `f`, the mean of the tilted shell
zero, such that the mean of the shell `k` is `3^{γk} f(3^{-k}(x - x₀))` for `k ∈ I` and zero for
`k ∉ I`. -/
theorem exists_shellTilt_mean (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d)
    {γ : ℝ} (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) (r : ℕ)
    (hr : Real.sqrt d ≤ 3 ^ r) (x₀ : Vec d) (I : Finset ℤ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ f : ShellField d,
      (∀ x i j, f x i j = ∫ g, g x i j
        ∂(ShellField.zeroShellLaw M.P).toMeasure.tilted fun g ↦ K * truncatedStrain cstar r g) ∧
      ∃ m : ℤ → ShellField d, (∀ k ∈ I, m k = scaledField γ k x₀ f) ∧ (∀ k ∉ I, ∀ x, m k x = 0) ∧
        ∀ k x i j, Integrable (fun ω : ℤ → ShellField d ↦ ω k x i j) (shellTilt M cstar r x₀ I K) ∧
          m k x i j = ∫ ω, ω k x i j ∂shellTilt M cstar r x₀ I K := by
  classical
  have hγ := hM.1
  subst hγ
  obtain ⟨C, hC, hfield⟩ := exists_tiltedField d cstar hcstar.1
  have hρ : IsModelZeroShellLaw cstar (ShellField.zeroShellLaw M.P) := ⟨hcstar, M, hM, hR, rfl⟩
  obtain ⟨f, hf, -, -, -⟩ := hfield _ hρ r hr K hK
  obtain ⟨f₀, hf₀, hs₀, -, -⟩ := hfield _ hρ r hr 0 le_rfl
  have hf₀z (x : Vec d) : f₀ x = 0 := by
    have h := hs₀ x
    rw [mul_zero] at h
    have h0 := matrixOperatorNorm_nonneg (f₀ x)
    have h1 := ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv f₀ x)
    have h2 := ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv f₀ x)
    unfold shellWeight at h
    rw [zpow_zero, mul_zero, zpow_zero, one_mul, one_mul] at h
    have h3 : matrixOperatorNorm (f₀ x) = 0 := by linarith only [h, h0, h1, h2]
    ext i j
    exact abs_nonpos_iff.1 ((abs_entry_le_matrixOperatorNorm (f₀ x) i j).trans_eq h3)
  refine ⟨f, fun x i j ↦ (hf x i j).2, fun k ↦ if k ∈ I then scaledField M.gamma k x₀ f else
    scaledField M.gamma k x₀ f₀, fun k hk ↦ ite_eq_left hk, fun k hk x ↦ ?_, fun k x i j ↦ ?_⟩
  · simp only [ite_eq_right hk]
    rw [scaledField_apply, hf₀z, smul_zero]
  by_cases hk : k ∈ I
  · obtain ⟨h1, h2⟩ := integral_shellTilt_eq cstar hcstar.1 M hM r x₀ I K hk hf x i j
    simp only [ite_eq_left hk]
    refine ⟨h1, Eq.trans ?_ h2.symm⟩
    rw [scaledField_apply]
    rfl
  · obtain ⟨h1, h2⟩ := integral_shellTilt_eq cstar hcstar.1 M hM r x₀ {k} 0
      (Finset.mem_singleton_self k) hf₀ x i j
    have hp : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
    have he := ShellField.measurable_eval_entry (d := d) x i j
    have hprob : IsProbabilityMeasure (M.P.toMeasure.map fun ω : ℤ → ShellField d ↦ ω k) :=
      (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
    have hlaw : (shellTilt M cstar r x₀ I K).map (fun ω ↦ ω k) =
        (shellTilt M cstar r x₀ {k} 0).map fun ω ↦ ω k := by
      rw [(shellTilt_spec cstar hcstar.1 M hM r x₀ I K).2.2.2 k hk,
        (shellTilt_spec cstar hcstar.1 M hM r x₀ {k} 0).2.2.1 k (Finset.mem_singleton_self k)]
      simp only [zero_mul, tilted_const]
    simp only [ite_eq_right hk]
    refine ⟨(integrable_map_measure he.aestronglyMeasurable hp.aemeasurable).1
      (hlaw ▸ (integrable_map_measure he.aestronglyMeasurable hp.aemeasurable).2 h1), ?_⟩
    have h3 : ∫ ω, ω k x i j ∂shellTilt M cstar r x₀ I K =
        ∫ ω, ω k x i j ∂shellTilt M cstar r x₀ {k} 0 := by
      rw [← integral_map hp.aemeasurable (f := fun g : ShellField d ↦ g x i j)
        he.aestronglyMeasurable, hlaw,
        integral_map hp.aemeasurable he.aestronglyMeasurable]
    rw [h3, h2, scaledField_apply]
    rfl

private theorem shellStrain_envPull (cstar γ : ℝ) (r : ℕ) (x₀ : Vec d) (k : ℤ)
    (ω : ℤ → ShellField d) :
    shellStrain cstar γ r x₀ k (ω k) = shellStrain cstar γ r 0 k (envPull 1 x₀ ω k) := by
  have h : normalizedShell γ k x₀ (ω k) = normalizedShell γ k 0 (envPull 1 x₀ ω k) := by
    refine ShellField.ext fun y ↦ ?_
    rw [normalizedShell_apply, normalizedShell_apply, so_envPull_one_apply, zero_add, add_comm]
  exact congrArg (truncatedStrain cstar r) h

/-- **The centre of the tilt.** The translation by `x₀` turns the tilted law with centre `x₀` into
the tilted law with centre zero. -/
theorem map_envPull_shellTilt (cstar : ℝ) (M : ABKModel d) (hR : IsRotationInvariant M) (r : ℕ)
    (x₀ : Vec d) (I : Finset ℤ) (K : ℝ) :
    (shellTilt M cstar r x₀ I K).map (envPull 1 x₀) = shellTilt M cstar r 0 I K := by
  have hφ : Measurable fun ω : ℤ → ShellField d ↦
      ∑ k ∈ I, K * shellStrain cstar M.gamma r 0 k (ω k) := by
    refine Finset.measurable_fun_sum _ fun k _ ↦ Measurable.const_mul ?_ K
    exact (measurable_shellStrain cstar M.gamma r 0 k).comp (measurable_pi_apply k)
  have hfun : (fun ω : ℤ → ShellField d ↦ ∑ k ∈ I, K * shellStrain cstar M.gamma r x₀ k (ω k)) =
      fun ω ↦ ∑ k ∈ I, K * shellStrain cstar M.gamma r 0 k (envPull 1 x₀ ω k) :=
    funext fun ω ↦ Finset.sum_congr rfl fun k _ ↦
      congrArg (K * ·) (shellStrain_envPull cstar M.gamma r x₀ k ω)
  have h := map_tilted_comp_of_map_eq (measurable_envPull (d := d) 1 x₀)
    (map_envPull M hR (one_mem _) x₀) hφ
  rw [← hfun] at h
  exact h

end QuenchedIntermittency.OrderTiltEvent
