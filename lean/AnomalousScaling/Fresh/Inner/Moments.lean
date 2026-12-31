module

public import AnomalousScaling.Frozen.Defs.betaAt
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AnomalousScaling.Fresh.InnerBound.Lemma
import AnomalousScaling.Prelim.Pullback.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Algsuperdiff.Section5.Support.ShellPerturbation

/-! # Integrability and moments of the inner matrix

The uniform bound and the moment estimate in AZ Proposition 3.8(a).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

variable {d : ℕ} [NeZero d]

theorem measurable_innerMatrix {ν : ℝ} (hν : 0 < ν) (l : ℤ) (x : Vec d) :
    Measurable (innerMatrix hν l x) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    measurable_innerMatrix_of hν l x
      (fun y _ i j ↦ measurable_coeffField_entry_of ν l y (Cutoff.measurableSet_lowerTailGoodSet d)
        (fun k _ a b ↦ (ShellField.measurable_eval_entry y a b).comp (measurable_pi_apply k)) i j) i j

theorem integrable_innerMatrix (M : ABKModel d) {ν : ℝ} (hν : 0 < ν) (l : ℤ) (x : Vec d) :
    Integrable (innerMatrix hν l x) M.P.toMeasure := by
  obtain ⟨A, hA, hbound⟩ := fr_inner_bound d
  have hm : Measurable fun ω ↦ (fun i j ↦ innerMatrix hν l x ω i j) :=
    measurable_innerMatrix hν l x
  have hs : StronglyMeasurable (innerMatrix hν l x) :=
    continuous_matrix (fun i j ↦ (continuous_apply j).comp (continuous_apply i))
      |>.comp_stronglyMeasurable hm.stronglyMeasurable
  refine integrable_of_norm_sub_le hs.aestronglyMeasurable
    (integrable_const (1 : Mat d)) (g := fun _ ↦ A) (integrable_const _) ?_
  filter_upwards with ω
  rw [norm_sub_rev]
  refine (Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm _).trans ?_
  rw [← Book.Ch02.matrixNorm_eq_matrixOperatorNorm]
  exact (hbound ν hν l x ω 1 one_pos).trans
    (mul_le_of_le_one_right hA.le (min_le_left _ _))

private theorem meanInnerFactor_bound {γ C : ℝ} (hd : 0 < d) (M : ABKModel d)
    (t : Set.Ioi (0 : ℝ))
    (hC : 0 ≤ C) (hm : (∫⁻ ω, ENNReal.ofReal (Book.Ch02.matrixOperatorNorm
        (innerMatrix t.2 0 0 ω - 1)) ∂M.P.toMeasure) ≤ ENNReal.ofReal (C * Real.sqrt γ)) :
    |meanInnerFactor M t| ≤ C * Real.sqrt γ := by
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let Q : (ℤ → ShellField d) → Mat d := innerMatrix t.2 0 0
  have hQ : Integrable Q M.P.toMeasure := integrable_innerMatrix M t.2 0 0
  have hD : Integrable (fun ω ↦ Q ω - 1) M.P.toMeasure := hQ.sub (integrable_const _)
  let T : Mat d →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap
  have htrace : meanInnerFactor M t = (d : ℝ)⁻¹ * ∫ ω, T (Q ω - 1) ∂M.P.toMeasure := by
    have hiT : (∫ ω, T (Q ω - 1) ∂M.P.toMeasure) =
        T (∫ ω, Q ω - 1 ∂M.P.toMeasure) := T.integral_comp_comm hD
    rw [hiT, integral_sub hQ (integrable_const _), integral_const]
    simp only [probReal_univ, one_smul]
    change (d : ℝ)⁻¹ * Matrix.trace (∫ ω, Q ω ∂M.P.toMeasure) - 1 =
      (d : ℝ)⁻¹ * Matrix.trace ((∫ ω, Q ω ∂M.P.toMeasure) - 1)
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, mul_sub, inv_mul_cancel₀ hdR.ne']
  have hpt (ω : ℤ → ShellField d) :
      |T (Q ω - 1)| ≤ (d : ℝ) * Book.Ch02.matrixOperatorNorm (Q ω - 1) := by
    change |∑ i, (Q ω - 1) i i| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin d, Book.Ch02.matrixOperatorNorm (Q ω - 1) :=
        Finset.sum_le_sum fun i _ ↦ Book.Ch02.abs_entry_le_matrixOperatorNorm _ i i
      _ = _ := by simp
  have hi := T.integrable_comp hD
  rw [htrace, abs_mul, abs_of_nonneg (inv_nonneg.mpr hdR.le), ← div_eq_inv_mul,
    div_le_iff₀ hdR]
  refine abs_integral_le_integral_abs.trans ?_
  have hlin : ENNReal.ofReal (∫ ω, |T (Q ω - 1)| ∂M.P.toMeasure) =
      ∫⁻ ω, ENNReal.ofReal |T (Q ω - 1)| ∂M.P.toMeasure :=
    ofReal_integral_eq_lintegral_ofReal hi.abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * Real.sqrt γ * d),
    hlin, mul_comm, ENNReal.ofReal_mul hdR.le]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (d : ℝ) * ENNReal.ofReal
        (Book.Ch02.matrixOperatorNorm (Q ω - 1)) ∂M.P.toMeasure :=
      lintegral_mono fun ω ↦ by rw [← ENNReal.ofReal_mul hdR.le]; exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ ≤ _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact mul_le_mul_right hm _

theorem inner_norm_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        (∀ t, |meanInnerFactor M t| ≤ C * Real.sqrt γ) ∧
        ∀ (l : ℤ) (x : Vec d),
          (∀ ω, Book.Ch02.matrixOperatorNorm (innerMatrix M.nu_pos l x ω - 1) ≤ C) ∧
          ∀ q : ℝ, 1 ≤ q →
            eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (innerMatrix M.nu_pos l x ω - 1))
              (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨C, γ₀, hC, hγ₀, hmoment⟩ := fr_inner_moment d cstar hcstar
  refine ⟨C, γ₀, hC, hγ₀, fun γ M hM hR hγ ↦ ⟨?_, fun l x ↦ ?_⟩⟩
  · intro t
    let N : ABKModel d := { M with nu := t.1, nu_pos := t.2 }
    have hb := (hmoment γ N hM hR hγ 0 0).2 1 le_rfl
    simp only [ENNReal.rpow_one, one_mul, Book.Ch02.matrixNorm_eq_matrixOperatorNorm] at hb
    exact meanInnerFactor_bound (zero_lt_two.trans_le M.shellPrefix.dimension) M t (zero_le_one.trans hC) hb
  · obtain ⟨hbound, hmom⟩ := hmoment γ M hM hR hγ l x
    simp only [Book.Ch02.matrixNorm_eq_matrixOperatorNorm] at hbound hmom
    refine ⟨hbound, fun q hq ↦ ?_⟩
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    have hm : Measurable fun ω ↦ Book.Ch02.matrixOperatorNorm (innerMatrix M.nu_pos l x ω - 1) :=
      ShellField.continuous_matrixOperatorNorm.measurable.comp
        (Measurable.of_eval_matrix _ fun i j ↦
          ((measurable_innerMatrix M.nu_pos l x).eval_matrix (i := i) (j := j)).sub measurable_const)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Book.Ch02.matrixOperatorNorm_nonneg _)]
    exact (ENNReal.rpow_le_rpow (hmom q hq) (by positivity)).trans_eq (by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one])

end AnomalousScaling.Fresh
