module

public import MatrixChaos.Brownian.Api.Basic
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Common.Euler.Defs.Product
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Common.Law.Independence
import MatrixChaos.Frozen.leftBrownian_spec

/-! # The restarted step and the increment are jointly independent of the past

`sections/06-pf-brownian.tex:47`. For the Brownian motion `G` restarted at `s`, the pair
`(𝐇^{(s)}_δ, G_{s+δ} - G_s)` is independent of the augmented past of `G` at `s`: the first entry is
an `L²` limit of functions of the restarted driver, and independence passes to limits.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The step `𝐇^{(s)}_δ` of the restarted left Brownian motion and the increment `G_{s+δ} - G_s`
are jointly independent of the augmented past of `G` at `s`. -/
theorem gram_indep_restart (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω => (leftBrownian (hG.shift s) β δ ω, G (s + δ) ω - G s ω))
      inferInstance) (augmentedFiltration P G hG.measurable s) P := by
  have hPD : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hSC : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  let 𝒮 : MeasurableSpace Ω := ⨆ u, MeasurableSpace.comap (fun ω => G (s + u) ω - G s ω) inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have h𝒮 : 𝒮 ≤ mΩ := iSup_le fun u => ((hG.shift s).measurable u).comap_le
  have hu (u : ℝ≥0) : Measurable[𝒮] (fun ω => G (s + u) ω - G s ω) :=
    Measurable.of_comap_le (le_iSup (fun u => MeasurableSpace.comap
      (fun ω => G (s + u) ω - G s ω) inferInstance) u)
  have hA := (leftBrownian_spec (hG.shift s) β δ).1
  have hLm : Measurable (leftBrownian (hG.shift s) β δ) := (leftBrownian (hG.shift s) β δ).stronglyMeasurable.measurable
  have hmeas : Measurable (fun ω => (leftBrownian (hG.shift s) β δ ω, G (s + δ) ω - G s ω)) :=
    hLm.prodMk ((hG.shift s).measurable δ)
  have hind : ∀ n : ℕ, Indep (MeasurableSpace.comap (fun ω =>
      ((Matrix.of.symm (eulerProduct (fun u ω => G (s + u) ω - G s ω) β δ (2 ^ n) ω) :
        Fin d → Fin d → ℝ), (Matrix.of.symm (G (s + δ) ω - G s ω) : Fin d → Fin d → ℝ)))
      inferInstance) (augmentedFiltration P G hG.measurable s) P := by
    intro n
    refine indep_of_indep_of_le_left (hG.indep_shift s) ?_
    have h1 : Measurable[𝒮] (eulerProduct (fun u ω => G (s + u) ω - G s ω) β δ (2 ^ n)) := by
      rw [eulerProduct_eq_eulerProd]
      exact measurable_eulerProd _ fun p _ => ((hu p.2).const_smul β).sub ((hu p.1).const_smul β)
    exact Measurable.comap_le (h1.prodMk (hu δ))
  have hconv : TendstoInMeasure P (fun (n : ℕ) ω =>
      ((Matrix.of.symm (eulerProduct (fun u ω => G (s + u) ω - G s ω) β δ (2 ^ n) ω) :
        Fin d → Fin d → ℝ), (Matrix.of.symm (G (s + δ) ω - G s ω) : Fin d → Fin d → ℝ))) atTop
      (fun ω => (Matrix.of.symm (leftBrownian (hG.shift s) β δ ω), Matrix.of.symm (G (s + δ) ω - G s ω))) := by
    refine tendstoInMeasure_prodMk hA.tendstoInMeasure ?_
    intro ε hε
    simp [hε.not_ge]
  exact Indep.comap_of_tendstoInMeasure (E := (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ))
    (𝒢 := augmentedFiltration P G hG.measurable s) ((augmentedFiltration P G hG.measurable).le s) hind hconv
    hmeas

end MatrixChaos
