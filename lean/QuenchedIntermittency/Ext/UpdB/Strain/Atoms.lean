module

public import QuenchedIntermittency.Ext.UpdB.Strain.Moments
import AnomalousScaling.Fresh.Shell.Laws
import AnomalousScaling.Prelim.Shared.OrthogonalReflection
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The axial strain has no atoms away from zero

Conjugation invariance makes a quadratic form in any deterministic unit
direction equidistributed with the first diagonal entry. In a coordinate plane,
equality to a fixed value along infinitely many directions forces both
diagonal entries to equal that value. The trace then excludes any nonzero atom.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling AnomalousScaling.Fresh
open Matrix
open scoped Matrix Polynomial

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

private theorem qiStrain_map_plane (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    (i : Fin d) (hi : i ≠ 0) (t : ℝ) :
    let A (ω : ℤ → ShellField d) := oneShellStationary 0 (ω 0)
    M.P.toMeasure.map (fun ω ↦ A ω 0 0) =
      M.P.toMeasure.map (fun ω ↦
        (A ω 0 0 + t * (A ω 0 i + A ω i 0) + t ^ 2 * A ω i i) / (1 + t ^ 2)) := by
  let A (ω : ℤ → ShellField d) := oneShellStationary 0 (ω 0)
  let a := (Real.sqrt (1 + t ^ 2))⁻¹
  let u : Fin d → ℝ := Pi.single 0 a + Pi.single i (a * t)
  have hden : 0 < 1 + t ^ 2 := by positivity
  have ha : a * a = (1 + t ^ 2)⁻¹ := by
    dsimp [a]
    rw [← mul_inv, Real.mul_self_sqrt hden.le]
  have hdot (v : Fin d → ℝ) : u ⬝ᵥ v = a * v 0 + a * t * v i := by
    simp [u, add_dotProduct, single_dotProduct]
  have hunit : (Pi.single (0 : Fin d) (1 : ℝ)) ⬝ᵥ Pi.single 0 1 = u ⬝ᵥ u := by
    rw [hdot]
    simp only [single_dotProduct, Pi.single_eq_same, mul_one, u, Pi.add_apply,
      Pi.single_eq_of_ne hi.symm, Pi.single_eq_of_ne hi, add_zero, zero_add]
    calc
      1 = (a * a) * (1 + t ^ 2) := by rw [ha, inv_mul_cancel₀ hden.ne']
      _ = a * a + a * t * (a * t) := by ring
  obtain ⟨R, hR⟩ := exists_orthogonalGroup_mulVec_eq _ _ hunit
  have hrow (j : Fin d) : R.1ᵀ 0 j = u j := by
    simpa only [transpose_apply, mulVec_single_one, col_apply] using congrFun hR j
  have hRt : R.1ᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_transpose]
    exact (mem_orthogonalGroup_iff' (Fin d) ℝ).1 R.2
  have hm : Measurable A := Measurable.of_eval fun j ↦
    Measurable.of_eval fun k ↦ (measurable_oneShellStationary_apply 0 j k).comp (measurable_pi_apply 0)
  have hmc : Measurable (fun ω ↦ R.1ᵀ * A ω * R.1) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable.comp hm
  let f : Mat d → ℝ := fun B ↦ B 0 0
  have hf : Measurable f := (measurable_pi_apply 0).comp (measurable_pi_apply 0)
  have he := congrArg (Measure.map f) (map_oneShellStationary_conj M γ cstar hM hRot 0 hRt)
  change (M.P.toMeasure.map A).map f = (M.P.toMeasure.map (fun ω ↦ R.1ᵀ * A ω * R.1)).map f at he
  rw [Measure.map_map hf hm, Measure.map_map hf hmc] at he
  refine he.trans (congrArg (fun F ↦ M.P.toMeasure.map F) (funext fun ω ↦ ?_))
  change (R.1ᵀ * A ω * R.1) 0 0 = _
  have hcol (j : Fin d) : R.1 j 0 = u j := hrow j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [hrow, Matrix.mul_apply, hcol]
  change u ⬝ᵥ (fun j ↦ A ω j ⬝ᵥ u) = _
  rw [hdot, dotProduct_comm (A ω 0) u, dotProduct_comm (A ω i) u, hdot, hdot]
  calc
    _ = (a * a) * (A ω 0 0 + t * (A ω 0 i + A ω i 0) + t ^ 2 * A ω i i) := by ring
    _ = _ := by rw [ha, div_eq_mul_inv, mul_comm]

private theorem qiStrain_ae_diag_eq (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (b : ℝ) (i : Fin d) :
    ∀ᵐ ω ∂M.P.toMeasure, oneShellStationary 0 (ω 0) 0 0 = b →
      oneShellStationary 0 (ω 0) i i = b := by
  by_cases hi : i = 0
  · subst i
    exact .of_forall fun _ h ↦ h
  let A (ω : ℤ → ShellField d) := oneShellStationary 0 (ω 0)
  let μ := M.P.toMeasure
  let Q (n : ℕ) (ω : ℤ → ShellField d) :=
    (A ω 0 0 + (n : ℝ) * (A ω 0 i + A ω i 0) + (n : ℝ) ^ 2 * A ω i i) / (1 + (n : ℝ) ^ 2)
  let S := {ω | A ω 0 0 = b}
  let T := {ω | A ω 0 0 = b ∧ A ω 0 i + A ω i 0 = 0 ∧ A ω i i = b}
  have hm (j k : Fin d) : Measurable (fun ω ↦ A ω j k) :=
    (measurable_oneShellStationary_apply 0 j k).comp (measurable_pi_apply 0)
  have hQ (n : ℕ) : Measurable (Q n) := by dsimp [Q]; fun_prop
  have hS : MeasurableSet S := measurableSet_eq_fun (hm 0 0) measurable_const
  have hT : MeasurableSet T :=
    hS.inter ((measurableSet_eq_fun ((hm 0 i).add (hm i 0)) measurable_const).inter
      (measurableSet_eq_fun (hm i i) measurable_const))
  have hmass (n : ℕ) : μ.real {ω | Q n ω = b} = μ.real S := by
    have h := qiStrain_map_plane M γ cstar hM hRot i hi (n : ℝ)
    change μ.map (fun ω ↦ A ω 0 0) = μ.map (Q n) at h
    have he := congrArg (fun m : Measure ℝ ↦ m {b}) h
    rw [Measure.map_apply (hm 0 0) (measurableSet_singleton b),
      Measure.map_apply (hQ n) (measurableSet_singleton b)] at he
    exact congrArg ENNReal.toReal he.symm
  let f (n : ℕ) : (ℤ → ShellField d) → ℝ := {ω | Q n ω = b}.indicator (fun _ ↦ 1)
  let g : (ℤ → ShellField d) → ℝ := T.indicator (fun _ ↦ 1)
  have hf (n : ℕ) : Measurable (f n) :=
    measurable_const.indicator (measurableSet_eq_fun (hQ n) measurable_const)
  have hlim (ω : ℤ → ShellField d) : Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)) := by
    by_cases hw : ω ∈ T
    · have hq (n : ℕ) : Q n ω = b := by
        change A ω 0 0 = b ∧ A ω 0 i + A ω i 0 = 0 ∧ A ω i i = b at hw
        dsimp only [Q]
        rw [hw.1, hw.2.1, hw.2.2]
        apply (div_eq_iff (by positivity)).2
        ring
      have e (n : ℕ) : f n ω = g ω := by
        simp only [f, g, indicator_of_mem hw, indicator_of_mem (show ω ∈ {ω | Q n ω = b} from hq n)]
      exact tendsto_const_nhds.congr (fun n ↦ (e n).symm)
    · let p : ℝ[X] := Polynomial.C (A ω 0 0 - b) +
          Polynomial.C (A ω 0 i + A ω i 0) * Polynomial.X +
          Polynomial.C (A ω i i - b) * Polynomial.X ^ 2
      have hp : p ≠ 0 := by
        intro e
        have h0 := congrArg (fun q : ℝ[X] ↦ q.coeff 0) e
        have h1 := congrArg (fun q : ℝ[X] ↦ q.coeff 1) e
        have h2 := congrArg (fun q : ℝ[X] ↦ q.coeff 2) e
        simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C, Polynomial.coeff_zero] at h0 h1 h2
        norm_num at h0 h1 h2
        exact hw ⟨sub_eq_zero.1 h0, h1, sub_eq_zero.1 h2⟩
      have hfinite : {n : ℕ | p.IsRoot (n : ℝ)}.Finite :=
        (p.finite_setOfPred_isRoot hp).preimage (Nat.cast_injective.injOn)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hfinite.eventually_cofinite_notMem.filter_mono atTop_le_cofinite] with n hn
      have hne : Q n ω ≠ b := by
        intro e
        apply hn
        have he := (div_eq_iff (show 1 + (n : ℝ) ^ 2 ≠ 0 by positivity)).1 e
        change p.eval (n : ℝ) = 0
        simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X] at he ⊢
        linarith only [he]
      simp only [g, f, indicator_of_notMem hw,
        indicator_of_notMem (show ω ∉ {ω | Q n ω = b} from hne)]
  have hI : Tendsto (fun n ↦ ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ (hf n).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall hlim)
    by_cases h : Q n ω = b <;> simp [f, h]
  have hmT : μ.real T = μ.real S := by
    have h' := tendsto_nhds_unique hI (tendsto_const_nhds (x := μ.real S) |>.congr
      fun n ↦ by
        rw [← hmass n]
        dsimp only [f]
        rw [integral_indicator (measurableSet_eq_fun (hQ n) measurable_const),
          setIntegral_const, smul_eq_mul, mul_one])
    dsimp only [g] at h'
    rwa [integral_indicator hT, setIntegral_const, smul_eq_mul, mul_one] at h'
  have hsub : T ⊆ S := fun _ h ↦ h.1
  have hnull : μ (S \ T) = 0 := by
    rw [measure_sdiff hsub hT.nullMeasurableSet (measure_ne_top μ T)]
    have he : μ T = μ S := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ T)
      (measure_ne_top μ S)).1 hmT
    rw [he, tsub_self]
  have ha : ∀ᵐ ω ∂μ, ω ∉ S \ T := by rw [ae_iff]; exact (by simpa only [not_not, ofPred_mem_eq] using hnull)
  filter_upwards [ha] with ω h hs
  have hmem : ω ∈ T := by by_contra ht; exact h ⟨hs, ht⟩
  exact hmem.2.2

/-- Each nonzero value is avoided almost surely by the axial strain of a model zero-shell law. -/
theorem ae_axialStrain_ne_zero_atom (cstar : ℝ) (ρ : ProbabilityMeasure (ShellField d))
    (hρ : IsModelZeroShellLaw cstar ρ) (b : ℝ) (hb : b ≠ 0) :
    ∀ᵐ j ∂ρ.toMeasure, axialStrain cstar hρ.1.1 j ≠ b := by
  obtain ⟨hcstar, M, hM, hRot, rfl⟩ := hρ
  let a := cstar ^ (-(1 / 2 : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos hcstar.1 _
  let u := b / a
  have hu : u ≠ 0 := div_ne_zero hb ha.ne'
  have hA := ae_all_iff.2 (fun i ↦ qiStrain_ae_diag_eq M M.gamma cstar hM hRot u i)
  have ht := ae_trace_oneShellStationary M M.gamma cstar hM 0 0
  have hP : ∀ᵐ ω ∂M.P.toMeasure, axialStrain cstar hcstar.1 (ω 0) ≠ b := by
    filter_upwards [hA, ht] with ω hw htrace he
    have h0 : oneShellStationary 0 (ω 0) 0 0 = u := by
      change a * oneShellStationary 0 (ω 0) 0 0 = b at he
      exact (eq_div_iff ha.ne').2 (by simpa only [mul_comm] using he)
    simp only [Matrix.trace, Matrix.diag_apply, hw _ h0] at htrace
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
    exact (mul_ne_zero hd hu) (by simpa using htrace)
  exact (ae_map_iff (measurable_pi_apply 0).aemeasurable
    (measurableSet_eq_fun (measurable_axialStrain (d := d) cstar hcstar.1) measurable_const).compl).2 hP

end QuenchedIntermittency
