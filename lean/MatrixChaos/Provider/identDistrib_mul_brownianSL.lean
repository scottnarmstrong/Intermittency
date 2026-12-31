module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Frozen.identDistrib_brownianSL
import Mathlib.Probability.IdentDistribIndep

/-! Proof of `MatrixChaos.identDistrib_mul_brownianSL`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `01-statements.tex:147` (by Proposition 2.5(ii)): the product of two independent random matrices
with the laws of `𝐅_s` and `𝐅_t` has the law of `𝐅_{s+t}`. -/
theorem identDistrib_mul_brownianSL (hd : 2 ≤ d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (s t : ℝ≥0) {A B : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : IdentDistrib A (brownianSL hG₀ s) P P₀) (hB : IdentDistrib B (brownianSL hG₀ t) P P₀)
    (hAB : IndepFun A B P) :
    IdentDistrib (fun ω => A ω * B ω) (brownianSL hG₀ (s + t)) P P₀ :=
by
  obtain ⟨hrestart, hind⟩ := brownianSL_restart hd hG₀ t s
  have hshiftLaw : IdentDistrib (brownianSL hG₀ t) (brownianSL (hG₀.shift s) t) P₀ P₀ :=
    (identDistrib_brownianSL hG₀ (hG₀.shift s) (fun _ : Fin 1 => t)).comp
      (measurable_pi_apply 0)
  have hshiftIndep : IndepFun (brownianSL hG₀ s) (brownianSL (hG₀.shift s) t) P₀ := by
    rw [IndepFun_iff_Indep]
    exact (indep_of_indep_of_le_right (indep_of_indep_of_le_left hind (le_iSup _ t))
      (measurable_brownianSL_augmentedFiltration hG₀ s).comap_le).symm
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hmul : Measurable (fun z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      z.1 * z.2) := (continuous_fst.matrix_mul continuous_snd).measurable
  have hprod := (hA.prodMk (hB.trans hshiftLaw) hAB hshiftIndep).comp hmul
  exact hprod.trans (IdentDistrib.of_ae_eq hprod.aemeasurable_snd hrestart.symm)

end MatrixChaos.Provider
