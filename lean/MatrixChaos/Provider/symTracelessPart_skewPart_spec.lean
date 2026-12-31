module

public import MatrixChaos.Frozen.Defs.symTracelessPart
public import MatrixChaos.Frozen.Defs.skewPart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Proof of the theorem `MatrixChaos.symTracelessPart_skewPart_spec` (the `01-statements.tex:10`
decomposition and its uniqueness). -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem symTracelessPart_skewPart_spec (hd : 2 ≤ d) (M : Matrix (Fin d) (Fin d) ℝ) :
    (M = (M.trace / d) • (1 : Matrix (Fin d) (Fin d) ℝ) + symTracelessPart M + skewPart M ∧
      (symTracelessPart M)ᵀ = symTracelessPart M ∧ (symTracelessPart M).trace = 0 ∧
      (skewPart M)ᵀ = -skewPart M) ∧
    ∀ S W : Matrix (Fin d) (Fin d) ℝ, Sᵀ = S → S.trace = 0 → Wᵀ = -W →
      M = (M.trace / d) • (1 : Matrix (Fin d) (Fin d) ℝ) + S + W →
      S = symTracelessPart M ∧ W = skewPart M := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun S W hS _ hW hM => ⟨?_, ?_⟩⟩
  · ext i j
    simp only [symTracelessPart, skewPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, transpose_apply,
      smul_eq_mul]
    ring
  · ext i j
    simp only [symTracelessPart, transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, one_apply,
      smul_eq_mul, eq_comm (a := i)]
    ring
  · simp only [symTracelessPart, trace_sub, trace_smul, trace_add, trace_transpose, trace_one,
      Fintype.card_fin, smul_eq_mul]
    field_simp
    ring
  · ext i j
    simp only [skewPart, transpose_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  all_goals
    ext i j
    have h1 := congrFun (congrFun hM i) j
    have h2 := congrFun (congrFun hM j) i
    have hS' : S j i = S i j := congrFun (congrFun hS i) j
    have hW' : W j i = -W i j := congrFun (congrFun hW i) j
    simp only [symTracelessPart, skewPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, transpose_apply,
      one_apply, smul_eq_mul, eq_comm (a := j)] at h1 h2 ⊢
    linarith

end MatrixChaos.Provider
