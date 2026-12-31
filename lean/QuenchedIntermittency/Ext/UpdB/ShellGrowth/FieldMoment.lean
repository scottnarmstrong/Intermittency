module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldTail

/-! # The second moment of the shell

If the heavy points are rare, `amp² lam₂ ≤ 1`, the second moment of the shell at the origin is at
most `C(d) A²`, uniformly in the size `amp` of the heavy bumps. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped NNReal

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

theorem abs_bumpShell_apply_le {A amp : ℝ} (hA : 0 ≤ A) (hamp : 0 ≤ amp) (η : ShotConfig d)
    (x : Vec d) (a b : Fin d) : |bumpShell A amp η x a b| ≤ shellConst d * (A * (1 + amp)) := by
  have h := (isLaplacianShell_bumpShell hA hamp η).1 x
  have h1 := ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv (bumpShell A amp η) x)
  have h2 := ShellField.matrixSecondDerivativeNorm_nonneg
    (ShellField.secondDeriv (bumpShell A amp η) x)
  have h3 := abs_entry_le_matrixOperatorNorm (bumpShell A amp η x) a b
  linarith only [h, h1, h2, h3]

private theorem abs_bumpShell_zero_le_of_light {A : ℝ} (hA : 0 ≤ A) (amp : ℝ) {η : ShotConfig d}
    (hη : ∀ c ∈ heavyCells d, (η c).1 = 0) (a b : Fin d) :
    |bumpShell A amp η 0 a b| ≤ shellConst d * A := by
  set j := bumpShell A amp η
  have h := j2Observable_bumpShell_le_of_light hA amp hη
  have h0 : (0 : Vec d) ∈ openCubeSet (originCube d 0) :=
    mem_openCubeSet_originCube_iff.2 fun i ↦ by norm_num
  have h1 := ShellField.matrixOperatorNorm_apply_le_unitCubeValueNorm j ⟨0, h0⟩
  have h2 := abs_entry_le_matrixOperatorNorm (j 0) a b
  have h3 := mul_nonneg (Real.sqrt_nonneg d) (ShellField.unitCubeDerivNorm_nonneg j)
  have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (ShellField.unitCubeSecondDerivNorm_nonneg j)
  rw [ShellField.j2Observable] at h
  linarith only [h, h1, h2, h3, h4]

/-- The constant of the upper bound for the second moment. It depends only on the dimension. -/
@[expose] noncomputable def momentConst (d : ℕ) : ℝ :=
  (1 + 4 * 3 ^ d) * (d ^ 2 * shellConst d ^ 2)

/-- The upper bound for the second moment of the shell, uniform in `amp`. -/
theorem secondMoment_shellLaw_le {A amp : ℝ} {lam₂ : ℝ≥0} (hA : 0 ≤ A) (hamp : 0 ≤ amp)
    (hlam : lam₂ ≤ 1) (hamp₂ : amp ^ 2 * lam₂ ≤ 1) :
    Integrable (fun j : ShellField d ↦ ∑ a, ∑ b, j 0 a b ^ 2) (bumpLaw d A amp lam₂).toMeasure ∧
      ∫ j : ShellField d, ∑ a, ∑ b, j 0 a b ^ 2 ∂(bumpLaw d A amp lam₂).toMeasure ≤
        momentConst d * A ^ 2 := by
  set S := shellConst d
  have hS : 0 ≤ S := zero_le_one.trans (one_le_shellConst d)
  let f (j : ShellField d) : ℝ := ∑ a, ∑ b, j 0 a b ^ 2
  have hf : Measurable f := Finset.measurable_fun_sum _ fun a _ ↦
    Finset.measurable_fun_sum _ fun b _ ↦ (ShellField.measurable_eval_entry 0 a b).pow_const 2
  have hsum {j : ShellField d} {K : ℝ} (hK : ∀ a b, |j 0 a b| ≤ K) : f j ≤ d ^ 2 * K ^ 2 := by
    refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      sq_le_sq' (abs_le.1 (hK a b)).1 (abs_le.1 (hK a b)).2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hf0 (j : ShellField d) : 0 ≤ f j := by positivity
  let Z : Set (ShotConfig d) := {η | ∀ c ∈ heavyCells d, (η c).1 = 0}
  have hZ : MeasurableSet Z := by
    simp only [Z, Set.ofPred_forall]
    exact .iInter fun c ↦ .iInter fun _ ↦
      (measurable_fst.comp (measurable_pi_apply c)) (measurableSet_singleton 0)
  let D : ℝ := d ^ 2 * (S * A) ^ 2
  have hD : 0 ≤ D := by positivity
  have hbound (η : ShotConfig d) :
      f (bumpShell A amp η) ≤ D + Zᶜ.indicator (fun _ ↦ D * (1 + amp) ^ 2) η := by
    by_cases hη : η ∈ Z
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hη), add_zero]
      exact hsum (abs_bumpShell_zero_le_of_light hA amp hη)
    · rw [Set.indicator_of_mem (Set.mem_compl hη)]
      refine (hsum (abs_bumpShell_apply_le hA hamp η 0)).trans ?_
      rw [show (d : ℝ) ^ 2 * (S * (A * (1 + amp))) ^ 2 = D * (1 + amp) ^ 2 by
        dsimp only [D]
        ring]
      exact le_add_of_nonneg_left hD
  have hind : Integrable (Zᶜ.indicator fun _ ↦ D * (1 + amp) ^ 2) (shotNoise d lam₂) :=
    (integrable_const _).indicator hZ.compl
  have hint : Integrable (fun η ↦ f (bumpShell A amp η)) (shotNoise d lam₂) :=
    ((integrable_const D).add hind).mono'
      (hf.comp (measurable_bumpShell A amp)).aestronglyMeasurable
      (ae_of_all _ fun η ↦ by
        rw [Real.norm_of_nonneg (hf0 _)]
        exact hbound η)
  have hm := (measurable_bumpShell (d := d) A amp).aemeasurable (μ := shotNoise d lam₂)
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hm).2 hint, ?_⟩
  change ∫ j, f j ∂((shotNoise d lam₂).map (bumpShell A amp)) ≤ _
  rw [integral_map hm hf.aestronglyMeasurable]
  refine (integral_mono hint ((integrable_const D).add hind) hbound).trans ?_
  have hprob : (shotNoise d lam₂).real Zᶜ ≤ 3 ^ d * lam₂ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (shotNoise_heavyCells_le d lam₂)
  rw [integral_add' (integrable_const D) hind, integral_const, probReal_univ, one_smul,
    integral_indicator_const _ hZ.compl, smul_eq_mul]
  have h1 : (1 + amp) ^ 2 * (lam₂ : ℝ) ≤ 4 := by
    have h2 : (lam₂ : ℝ) ≤ 1 := by exact_mod_cast hlam
    have h3 := mul_nonneg (sq_nonneg (1 - amp)) lam₂.2
    change 0 ≤ (1 - amp) ^ 2 * (lam₂ : ℝ) at h3
    nlinarith only [h2, h3, hamp₂]
  calc
    _ ≤ D + 3 ^ d * lam₂ * (D * (1 + amp) ^ 2) := by gcongr
    _ = D + 3 ^ d * D * ((1 + amp) ^ 2 * lam₂) := by ring
    _ ≤ D + 3 ^ d * D * 4 := by gcongr
    _ = _ := by
      dsimp only [D, momentConst]
      ring

end QuenchedIntermittency.ShellGrowth
