module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import IntermittentField.Frozen.Defs.generator

/-! Proof of the theorem `IntermittentField.generator_eq_integral_isSlBrownian`
(`sections/01-statements.tex:98, sections/01-statements.tex:496`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem generator_eq_integral_isSlBrownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Mat d}
    (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) {r : ℕ} (f : (Fin r → Mat d) → ℝ)
    (U : Fin r → Mat d) :
    Integrable (fun ω ↦ fderiv ℝ (fderiv ℝ f) U (fun j ↦ U j * G 1 ω) (fun j ↦ U j * G 1 ω)) P ∧
    generator f U = (1 / 2 : ℝ) * ∫ ω, fderiv ℝ (fderiv ℝ f) U (fun j ↦ U j * G 1 ω)
      (fun j ↦ U j * G 1 ω) ∂P := by
  classical
  set B := fderiv ℝ (fderiv ℝ f) U
  set v : Fin d → Fin d → Fin r → Mat d := fun a b j ↦ U j * Matrix.single a b 1
  have hx : ∀ ω, (fun j ↦ U j * G 1 ω) = ∑ a, ∑ b, G 1 ω a b • v a b := by
    intro ω
    funext j
    conv_lhs => rw [Matrix.matrix_eq_sum_single (G 1 ω)]
    simp only [v, Finset.sum_apply, Pi.smul_apply, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Matrix.mul_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have hswap : ∀ F : Fin d → Fin d → Fin d → Fin d → ℝ,
      ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := by
    intro F
    calc ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ a, ∑ c, ∑ e, ∑ b, F a b c e :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
      _ = ∑ c, ∑ e, ∑ a, ∑ b, F a b c e := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
  have hpt : ∀ ω, B (fun j ↦ U j * G 1 ω) (fun j ↦ U j * G 1 ω) =
      ∑ a, ∑ b, ∑ c, ∑ e, (G 1 ω a b * G 1 ω c e) * B (v a b) (v c e) := by
    intro ω
    rw [hx ω]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [hswap]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  have hint : ∀ a b c e, Integrable (fun ω ↦ (G 1 ω a b * G 1 ω c e) * B (v a b) (v c e)) P :=
    fun a b c e ↦ (((hG.cov 1).1 a b).1.integrable_mul ((hG.cov 1).1 c e).1).mul_const _
  have hcov : ∀ a b c e, ∫ ω, G 1 ω a b * G 1 ω c e ∂P = MatrixChaos.chat d a b c e := by
    intro a b c e
    have h := congrFun (congrFun (congrFun (congrFun (hG.cov 1).2 a) b) c) e
    simpa [MatrixChaos.covTensor, MatrixChaos.chat] using h
  simp_rw [hpt]
  refine ⟨integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦ hint a b c e, ?_⟩
  rw [generator]
  congr 1
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦ hint a b c e]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦
    integrable_finsetSum _ fun e _ ↦ hint a b c e]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦ hint a b c e]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [integral_finsetSum _ fun e _ ↦ hint a b c e]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_mul_const, hcov]

end IntermittentField.Provider
