module

public import MatrixChaos.Frozen.Defs.symTracelessPart
public import MatrixChaos.Frozen.Defs.skewPart
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Linear images of Gaussian matrices

A linear image of a Gaussian random matrix is Gaussian; the maps `M ↦ S_M` and `M ↦ Ω_M` of
`01-statements.tex:10` are linear (`sections/06-pf-brownian.tex:4`). -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Tensor

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

theorem hasGaussianLaw_linearMap_matrix {F : Type*} [TopologicalSpace F] [AddCommGroup F]
    [IsTopologicalAddGroup F] [Module ℝ F] [ContinuousSMul ℝ F] [MeasurableSpace F]
    [BorelSpace F] (hG : HasGaussianLaw G P) (L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] F) :
    HasGaussianLaw (fun ω => L (G ω)) P :=
  hG.map_of_measurable ⟨L, L.continuous_of_finiteDimensional⟩
    L.continuous_of_finiteDimensional.measurable

/-- `M ↦ S_M` as a linear map. -/
@[expose] noncomputable def symTracelessPartLinear :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun := symTracelessPart
  map_add' M N := by
    simp only [symTracelessPart, transpose_add, trace_add, add_div, add_smul, smul_add]
    abel
  map_smul' c M := by
    simp only [symTracelessPart, transpose_smul, trace_smul, smul_eq_mul, RingHom.id_apply,
      smul_sub, smul_add, smul_smul, mul_comm c, div_mul_eq_mul_div]

/-- `M ↦ Ω_M` as a linear map. -/
@[expose] noncomputable def skewPartLinear :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun := skewPart
  map_add' M N := by
    simp only [skewPart, transpose_add, smul_sub, smul_add]
    abel
  map_smul' c M := by
    simp only [skewPart, transpose_smul, RingHom.id_apply, smul_sub, smul_smul, mul_comm c]

end MatrixChaos.Tensor
