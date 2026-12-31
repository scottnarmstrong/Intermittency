module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.eulerProductRight
public import MatrixChaos.Frozen.Defs.expProductRight
public import MatrixChaos.Frozen.Defs.meshMean
import MatrixChaos.Brownian.Mesh.Uniform
import MatrixChaos.Brownian.Mesh.Products
import MatrixChaos.Frozen.brownianSL_spec
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Common.Euler.Defs.Product
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Proof of `MatrixChaos.tendstoInL2_eulerProductRight_brownianSL`: the Euler products of `𝐅` multiplying on the
right, and their mean-normalized exponential versions, converge in `L²` to `𝐅_T`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

omit [IsProbabilityMeasure P] in
private theorem meshMean_transpose (β : ℝ) (T : ℝ≥0) (N : ℕ) :
    meshMean P (fun t ω => (G t ω)ᵀ) β T N = meshMean P G β T N := by
  simp only [meshMean, ← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.trace_transpose]

omit [MeasurableSpace Ω] in
private theorem transpose_expProductRight (T : ℝ≥0) (N : ℕ) (ω : Ω) :
    (expProductRight G T N ω)ᵀ = expProduct (fun t ω => (G t ω)ᵀ) 1 T N ω := by
  simp only [expProductRight, expProduct, Matrix.transpose_list_prod, List.map_map,
    ← List.map_reverse, Function.comp_def, one_smul, meshIncrement, ← Matrix.transpose_sub,
    Matrix.exp_transpose]

theorem tendstoInL2_eulerProductRight_brownianSL (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) {T : ℝ≥0} (hT : 0 < T) :
    (∀ᶠ N in atTop, meshMean P G 1 T N ≠ 0) ∧
      TendstoInL2 P (fun N => eulerProductRight G T N) atTop (brownianSL hG T) ∧
      TendstoInL2 P (fun N ω => meshMean P G 1 T N ^ (-(N : ℤ)) • expProductRight G T N ω) atTop
        (brownianSL hG T) := by
  let Gt := fun t ω => (G t ω)ᵀ
  let L := fun ω => (brownianSL hG T ω)ᵀ
  have hdya : TendstoInL2 P (fun n : ℕ => eulerProduct Gt 1 T (2 ^ n)) atTop L := by
    have h := (brownianSL_spec hG T).1
    refine ⟨fun i j => h.1 j i, fun i j => ?_⟩
    simpa only [Gt, L, ← transpose_eulerProductRight, Matrix.transpose_apply] using h.2 j i
  have he := Brownian.Mesh.tendstoInL2_uniform hT (hG.transpose hd) hdya
  obtain ⟨hm, hx⟩ := Brownian.Mesh.tendstoInL2_normalizedExp hd (hG.transpose hd) 1 hT he
  refine ⟨?_, ⟨fun i j => he.1 j i, fun i j => ?_⟩, ⟨fun i j => hx.1 j i, fun i j => ?_⟩⟩
  · simpa only [meshMean_transpose] using hm
  · simpa only [L, ← transpose_eulerProductRight, Matrix.transpose_apply] using he.2 j i
  · simpa only [L, meshMean_transpose, ← transpose_expProductRight, ← Matrix.transpose_smul,
      Matrix.transpose_apply] using hx.2 j i

end MatrixChaos.Provider
