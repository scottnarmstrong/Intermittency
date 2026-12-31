module

public import AnomalousScaling.Model.Core.Model
import AnomalousScaling.Prelim.Pullback.Field
import Algsuperdiff.Section3.Cutoff.Summability
import Mathlib.Probability.Independence.InfinitePi

/-! # The law of the cutoff field viewed from another triadic scale

The first step of AZ Proposition 3.8 uses the shifted and rescaled shell
sequence from Assumption 1.1(i).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.Fresh

variable {d : ℕ}

private noncomputable def scaleEnv (γ : ℝ) (l : ℤ) (ω : ℤ → ShellField d)
    (k : ℤ) : ShellField d :=
  ShellField.triadicScale γ (-l) (ω (k + l))

private theorem measurable_scaleEnv (γ : ℝ) (l : ℤ) :
    Measurable (scaleEnv (d := d) γ l) :=
  Measurable.of_eval fun k ↦
    (ShellField.measurable_triadicScale γ (-l)).comp (measurable_pi_apply (k + l))

private theorem triadicScale_shift (γ : ℝ) (k l : ℤ) (j : ShellField d) :
    ShellField.triadicScale γ (-l) (ShellField.triadicScale γ (k + l) j) =
      ShellField.triadicScale γ k j := by
  apply ShellField.ext
  intro x
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have hs : ((3 : ℝ) ^ (k + l))⁻¹ * ((3 : ℝ) ^ (-l))⁻¹ = ((3 : ℝ) ^ k)⁻¹ := by
    rw [zpow_neg, inv_inv, zpow_add₀ h3, mul_inv_rev, mul_right_comm,
      inv_mul_cancel₀ (zpow_ne_zero _ h3), one_mul]
  have ha : Real.rpow 3 (γ * ((-l : ℤ) : ℝ)) * Real.rpow 3 (γ * ((k + l : ℤ) : ℝ)) =
      Real.rpow 3 (γ * (k : ℝ)) := by
    change (3 : ℝ) ^ (γ * ((-l : ℤ) : ℝ)) * 3 ^ (γ * ((k + l : ℤ) : ℝ)) = 3 ^ (γ * (k : ℝ))
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    push_cast
    ring
  simp only [ShellField.triadicScale_apply, smul_smul, hs, ha]

private theorem measurePreserving_scaleEnv (M : ABKModel d) (l : ℤ) :
    MeasurePreserving (scaleEnv M.gamma l) M.P.toMeasure M.P.toMeasure := by
  refine ⟨measurable_scaleEnv M.gamma l, ?_⟩
  let μ := M.P.toMeasure
  let μ₀ := (ShellField.zeroShellLaw M.P).toMeasure
  have hmarg (k : ℤ) : μ.map (fun ω ↦ ω k) = μ₀.map (ShellField.triadicScale M.gamma k) := by
    simpa only [μ, μ₀, ShellField.shellMarginalLaw, ProbabilityMeasure.toMeasure_map] using
      congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling k)
  have heval (k : ℤ) : μ.map (fun ω ↦ scaleEnv M.gamma l ω k) = μ.map (fun ω ↦ ω k) := by
    change μ.map (ShellField.triadicScale M.gamma (-l) ∘ fun ω ↦ ω (k + l)) = _
    have hp : Measurable (fun ω : ℤ → ShellField d ↦ ω (k + l)) := measurable_pi_apply _
    have hmap := Measure.map_map (μ := μ)
      (ShellField.measurable_triadicScale (d := d) M.gamma (-l))
      hp
    rw [← hmap, hmarg (k + l), Measure.map_map (ShellField.measurable_triadicScale _ _)
      (ShellField.measurable_triadicScale _ _), hmarg k]
    congr 1
    exact funext (triadicScale_shift M.gamma k l)
  have hind := M.shellPrefix.independent
  have hs : iIndepFun (fun (k : ℤ) (ω : ℤ → ShellField d) ↦ scaleEnv M.gamma l ω k) μ :=
    (hind.precomp (g := fun k : ℤ ↦ k + l) (fun _ _ h ↦ add_right_cancel h)).comp
      (fun _ ↦ ShellField.triadicScale M.gamma (-l))
      (fun _ ↦ ShellField.measurable_triadicScale _ _)
  have h1 := (iIndepFun_iff_map_fun_eq_infinitePi_map (P := μ)
    (X := fun (k : ℤ) (ω : ℤ → ShellField d) ↦ ω k) fun k ↦ measurable_pi_apply k).1 hind
  have h2 := (iIndepFun_iff_map_fun_eq_infinitePi_map (P := μ)
    (X := fun (k : ℤ) (ω : ℤ → ShellField d) ↦ scaleEnv M.gamma l ω k)
    fun k ↦ (ShellField.measurable_triadicScale _ _).comp (measurable_pi_apply (k + l))).1 hs
  change μ.map (scaleEnv M.gamma l) = μ
  rw [show scaleEnv M.gamma l = fun ω k ↦ scaleEnv M.gamma l ω k from rfl, h2]
  simp only [heval]
  rw [← h1]
  exact Measure.map_id

/-- After scaling space by `3^l` and the coefficient by `3^(-γl)`, the cutoff law is
the original scale-zero cutoff law with the corresponding molecular parameter. -/
theorem cutoff_rescaling (M : ABKModel d) (l : ℤ) (ν : ℝ) :
    ∃ T : (ℤ → ShellField d) → (ℤ → ShellField d),
      MeasurePreserving T M.P.toMeasure M.P.toMeasure ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ x : Vec d,
          coeffField (ν * (3 : ℝ) ^ (-(M.gamma * l))) 0 (T ω) x =
            (3 : ℝ) ^ (-(M.gamma * l)) • coeffField ν l ω ((3 : ℝ) ^ l • x) := by
  refine ⟨scaleEnv M.gamma l, measurePreserving_scaleEnv M l, ?_⟩
  have hgood := Cutoff.ae_lowerTailGood M
  filter_upwards [hgood, (measurePreserving_scaleEnv M l).quasiMeasurePreserving.ae hgood]
    with ω hω hT x
  let c : ℝ := (3 : ℝ) ^ (-(M.gamma * l))
  have hterm (r : ℕ) :
      scaleEnv M.gamma l ω (0 - (r : ℤ)) x = c • ω (l - r) ((3 : ℝ) ^ l • x) := by
    have hr : 0 - (r : ℤ) + l = l - r := by omega
    simp only [scaleEnv, hr, ShellField.triadicScale_apply, Int.cast_neg, mul_neg,
      zpow_neg, inv_inv, c, Real.rpow_eq_pow]
  have hval (a : ℝ) (m : ℤ) (η : ℤ → ShellField d) (hη : Cutoff.LowerTailGood η)
      (z : Vec d) (i j : Fin d) :
      coeffField a m η z i j = a * (1 : Mat d) i j + ∑' r : ℕ, η (m - r) z i j := by
    rw [coeffField, dite_eq_left hη, Cutoff.coefficientCutoff_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Cutoff.cutoff_apply_entry]
  ext i j
  change coeffField (ν * c) 0 (scaleEnv M.gamma l ω) x i j =
    (c • coeffField ν l ω ((3 : ℝ) ^ l • x)) i j
  simp only [hval _ 0 _ hT, Matrix.smul_apply, smul_eq_mul, hval _ l _ hω]
  simp only [hterm, Matrix.smul_apply, smul_eq_mul, tsum_mul_left]
  ring

end AnomalousScaling.Fresh
