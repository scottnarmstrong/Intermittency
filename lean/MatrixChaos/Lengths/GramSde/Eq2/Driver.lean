module

public import MatrixChaos.Lengths.GramSde.Eq.Sym
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Common.Euler.Defs.Driver
import MatrixChaos.Lengths.GramSde.Eq.ProductRule
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Brownian.Api.Basic

/-! # The symmetric part of `G` as a driver adapted to the augmented filtration

`sections/06-pf-brownian.tex:47`: `𝐒 = (G + Gᵗ)/2` is a Brownian motion on `𝔭` adapted to the augmented
filtration of `G`, with increments independent of the past, hence an Euler driver on every `[0, Λ]` (the
hypotheses of the isometry for `∑ X ΔS Y`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

private theorem gram2_continuous_sym :
    Continuous fun A : Matrix (Fin d) (Fin d) ℝ => (1 / 2 : ℝ) • (A + Aᵀ) := by fun_prop

/-- `𝐒_t` is measurable for the augmented past at `t`. -/
theorem gram2_sym_adapted (hG : IsSlBrownian P G σS2 σΩ2) (t : ℝ≥0) :
    Measurable[augmentedFiltration P G hG.measurable t] (gramSym G t) := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  exact gram2_continuous_sym.measurable.comp (gram_measurable_augmented hG (le_refl t))

/-- The increments of `𝐒` are independent of the augmented past. -/
theorem gram2_sym_indep (hG : IsSlBrownian P G σS2 σΩ2) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => gramSym G t ω - gramSym G s ω) inferInstance)
      (augmentedFiltration P G hG.measurable s) P := by
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  refine indep_of_indep_of_le_left (hG.indep_shift s) ((le_iSup (fun u : ℝ≥0 =>
    MeasurableSpace.comap (fun ω => G (s + u) ω - G s ω) inferInstance) u).trans' ?_)
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  refine Measurable.comap_le ?_
  have := gram2_continuous_sym.measurable.comp (comap_measurable (fun ω => G (s + u) ω - G s ω))
  convert this using 2 with ω
  simp only [gramSym, Function.comp_apply, ← smul_sub, transpose_sub]
  abel_nf

/-- `𝐒` is an Euler driver on every `[0, Λ]`. -/
theorem gram2_sym_driver (hG : IsSlBrownian P G σS2 σΩ2) (Λ : ℝ≥0) :
    IsEulerDriver P Λ (1 ^ 2 * ⨆ (i) (j) (k) (l), |isoTensor d σS2 0 i j k l|) (gramSym G)
      (fun _ i j k l => 1 ^ 2 * isoTensor d σS2 0 i j k l) :=
  (funext fun t => funext fun ω => one_smul ℝ (gramSym G t ω) :
    (fun t ω => (1 : ℝ) • gramSym G t ω) = gramSym G) ▸
    (isSlBrownian_gramSym hG).isEulerDriver 1 Λ

end MatrixChaos
