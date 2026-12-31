module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.expProduct
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.meshMean
import MatrixChaos.Brownian.Mesh.Uniform
import MatrixChaos.Brownian.Mesh.Products
import MatrixChaos.Frozen.leftBrownian_spec

/-! Proof of `MatrixChaos.tendstoInL2_eulerProduct_leftBrownian`: the Euler products of `𝐇`, and their mean-normalized
exponential versions, converge in `L²` to `𝐇_T` (`01-statements.tex:96-100`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

theorem tendstoInL2_eulerProduct_leftBrownian (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (_hS : 0 ≤ σS2)
    (_hΩ : 0 ≤ σΩ2) (_hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {T : ℝ≥0} (hT : 0 < T) :
    (∀ᶠ N in atTop, meshMean P G β T N ≠ 0) ∧
      TendstoInL2 P (fun N => eulerProduct G β T N) atTop (leftBrownian hG β T) ∧
      TendstoInL2 P (fun N ω => meshMean P G β T N ^ (-(N : ℤ)) • expProduct G β T N ω) atTop
        (leftBrownian hG β T) := by
  have hEuler := Brownian.Mesh.tendstoInL2_uniform hT hG (leftBrownian_spec hG β T).1
  obtain ⟨hm, hExp⟩ := Brownian.Mesh.tendstoInL2_normalizedExp hd hG β hT hEuler
  exact ⟨hm, hEuler, hExp⟩

end MatrixChaos.Provider
