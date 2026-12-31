module

public import MatrixChaos.Common.Euler.L2.Energy
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Probability.Independence.Integration

/-! # One orthogonal two-sided update

For a centred square-integrable `U` independent of `m` and `m`-measurable `S, X, Y, Z` with
`|X|²|Y|² ≤ K |Z|²` pointwise, the update `S + X U Y` is orthogonal to `S` in `L²` and
`E|X U Y|² ≤ K E|U|² E|Z|²`.  This is the one-step estimate behind the isometry for the Gram
equation (`energy_add_indep_mul_le` is its one-sided case).
-/

public section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem gramMeasurable_mul {m : MeasurableSpace Ω} {X Y : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : Measurable[m] X) (hY : Measurable[m] Y) : Measurable[m] (fun ω => X ω * Y ω) := by
  let := m
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun l _ => hX.eval_matrix.mul hY.eval_matrix

private theorem gramStep_measurable_sq :
    Measurable fun M : Matrix (Fin d) (Fin d) ℝ => frobNorm M ^ 2 := by
  simpa only [Real.rpow_two] using (continuous_frobNorm_rpow (d := d) (q := 2) zero_le_two).measurable

private theorem gramStep_sq_le {X U Y : Matrix (Fin d) (Fin d) ℝ} :
    frobNorm (X * U * Y) ^ 2 ≤ frobNorm X ^ 2 * frobNorm Y ^ 2 * frobNorm U ^ 2 := by
  have h1 := (frobNorm_mul_le (X * U) Y).trans
    (mul_le_mul_of_nonneg_right (frobNorm_mul_le X U) (frobNorm_nonneg Y))
  have := pow_le_pow_left₀ (frobNorm_nonneg _) h1 2
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **One update.**  See the module docstring. -/
theorem gramStep_energy_le [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ) (s : ℝ≥0)
    {U S X Y Z : Ω → Matrix (Fin d) (Fin d) ℝ} {K : ℝ}
    (hUm : Measurable U) (hind : Indep (MeasurableSpace.comap U inferInstance) (𝓕 s) P)
    (hS : Measurable[𝓕 s] S) (hX : Measurable[𝓕 s] X) (hY : Measurable[𝓕 s] Y)
    (hZ : Measurable[𝓕 s] Z)
    (hU : ∀ i j, MemLp (fun ω => U ω i j) 2 P) (hmean : ∀ i j, ∫ ω, U ω i j ∂P = 0)
    (hS₂ : ∀ i j, MemLp (fun ω => S ω i j) 2 P) (hZ₂ : ∀ i j, MemLp (fun ω => Z ω i j) 2 P)
    (hb : ∀ ω, frobNorm (X ω) ^ 2 * frobNorm (Y ω) ^ 2 ≤ K * frobNorm (Z ω) ^ 2) :
    (∀ i j, MemLp (fun ω => (S ω + X ω * U ω * Y ω) i j) 2 P) ∧
      EulerL2.energy P (fun ω => S ω + X ω * U ω * Y ω) ≤
        EulerL2.energy P S + K * EulerL2.energy P U * EulerL2.energy P Z := by
  have hT : Measurable[𝓕 s] fun ω => (S ω, X ω, Y ω, Z ω) :=
    hS.prodMk (hX.prodMk (hY.prodMk hZ))
  have hi : IndepFun U (fun ω => (S ω, X ω, Y ω, Z ω)) P :=
    (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_right hind hT.comap_le)
  have hXm : Measurable X := hX.mono (𝓕.le s) le_rfl
  have hYm : Measurable Y := hY.mono (𝓕.le s) le_rfl
  have hZm : Measurable Z := hZ.mono (𝓕.le s) le_rfl
  have hSm : Measurable S := hS.mono (𝓕.le s) le_rfl
  have hVm : Measurable fun ω => X ω * U ω * Y ω :=
    gramMeasurable_mul (gramMeasurable_mul hXm hUm) hYm
  have hiUZ : IndepFun U Z P := hi.comp measurable_id (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hint : Integrable (fun ω => frobNorm (Z ω) ^ 2 * frobNorm (U ω) ^ 2) P :=
    (hiUZ.symm.comp gramStep_measurable_sq gramStep_measurable_sq).integrable_mul
      (EulerL2.integrable_sq_frobNorm hZ₂) (EulerL2.integrable_sq_frobNorm hU)
  have hVsq (ω : Ω) : frobNorm (X ω * U ω * Y ω) ^ 2 ≤ K * (frobNorm (Z ω) ^ 2 * frobNorm (U ω) ^ 2) := by
    calc _ ≤ _ := gramStep_sq_le
      _ ≤ K * frobNorm (Z ω) ^ 2 * frobNorm (U ω) ^ 2 :=
        mul_le_mul_of_nonneg_right (hb ω) (sq_nonneg _)
      _ = _ := by ring
  have hV₂ : ∀ i j, MemLp (fun ω => (X ω * U ω * Y ω) i j) 2 P := fun i j => by
    refine (memLp_two_iff_integrable_sq
      ((hVm.eval_matrix (i := i) (j := j)).aestronglyMeasurable)).2 ?_
    refine Integrable.mono' (hint.const_mul K)
      ((hVm.eval_matrix (i := i) (j := j)).pow_const 2).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine le_trans ?_ (hVsq ω)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_frobNorm _ i j) 2
  have horth : ∀ i j, ∫ ω, S ω i j * (X ω * U ω * Y ω) i j ∂P = 0 := by
    intro i j
    have heq (ω : Ω) : S ω i j * (X ω * U ω * Y ω) i j =
        ∑ a, ∑ b, U ω a b * (S ω i j * X ω i a * Y ω b j) := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hW (a b : Fin d) : Integrable (fun ω => S ω i j * X ω i a * Y ω b j) P := by
      refine Integrable.mono'
        (((hS₂ i j).integrable_sq.add ((EulerL2.integrable_sq_frobNorm hZ₂).const_mul K)).div_const 2)
        ((hSm.eval_matrix.mul hXm.eval_matrix).mul hYm.eval_matrix).aestronglyMeasurable
        (.of_forall fun ω => ?_)
      have h1 : |X ω i a| * |Y ω b j| ≤ frobNorm (X ω) * frobNorm (Y ω) :=
        mul_le_mul (abs_apply_le_frobNorm _ _ _) (abs_apply_le_frobNorm _ _ _) (abs_nonneg _)
          (frobNorm_nonneg _)
      have h2 : (frobNorm (X ω) * frobNorm (Y ω)) ^ 2 ≤ K * frobNorm (Z ω) ^ 2 := by
        rw [mul_pow]; exact hb ω
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |S ω i j| * |X ω i a| * |Y ω b j| = |S ω i j| * (|X ω i a| * |Y ω b j|) := by ring
        _ ≤ |S ω i j| * (frobNorm (X ω) * frobNorm (Y ω)) := by gcongr
        _ ≤ _ := by
          simp only [Pi.add_apply]
          nlinarith [sq_abs (S ω i j), sq_nonneg (|S ω i j| - frobNorm (X ω) * frobNorm (Y ω))]
    have hUW (a b : Fin d) : IndepFun (fun ω => U ω a b) (fun ω => S ω i j * X ω i a * Y ω b j) P := by
      have hg : Measurable fun t : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ×
          Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => t.1 i j * t.2.1 i a * t.2.2.1 b j :=
        (((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst).mul
          ((Matrix.measurable_apply (i := i) (j := a)).comp (measurable_fst.comp measurable_snd))).mul
          ((Matrix.measurable_apply (i := b) (j := j)).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      exact hi.comp (Matrix.measurable_apply (i := a) (j := b)) hg
    have hUi (a b : Fin d) : Integrable (fun ω => U ω a b * (S ω i j * X ω i a * Y ω b j)) P :=
      (hUW a b).integrable_mul ((hU a b).integrable one_le_two) (hW a b)
    simp only [heq]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hUi a b]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hUi a b]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [(hUW a b).integral_fun_mul_eq_mul_integral (hU a b).aestronglyMeasurable
      (hW a b).aestronglyMeasurable, hmean, zero_mul]
  refine ⟨fun i j => (hS₂ i j).add (hV₂ i j), ?_⟩
  rw [EulerL2.energy_add_of_orthogonal hS₂ hV₂ horth]
  refine add_le_add_right ?_ _
  have hfin := hiUZ.symm.comp gramStep_measurable_sq gramStep_measurable_sq
  calc EulerL2.energy P (fun ω => X ω * U ω * Y ω)
      ≤ ∫ ω, K * (frobNorm (Z ω) ^ 2 * frobNorm (U ω) ^ 2) ∂P :=
        integral_mono (EulerL2.integrable_sq_frobNorm hV₂) (hint.const_mul K) hVsq
    _ = K * EulerL2.energy P Z * EulerL2.energy P U := by
        have := hfin.integral_fun_mul_eq_mul_integral
          (EulerL2.integrable_sq_frobNorm hZ₂).aestronglyMeasurable
          (EulerL2.integrable_sq_frobNorm hU).aestronglyMeasurable
        simp only [Function.comp_apply] at this
        rw [integral_const_mul, this]
        simp only [EulerL2.energy, mul_assoc]
    _ = _ := by ring

end MatrixChaos
