module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.tensorH
import MatrixChaos.Brownian.Api.Basic
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Frozen.moments_of_hasCov_isoTensor

/-! # The Itô equations of the matrix Brownian motions: shared inputs

Inputs of the instantiation of the Itô layer (`Common/Ito`) with the driver `β G` and the augmented
filtration of `G` (`sections/06-pf-brownian.tex:12`, `01-statements.tex:89,94,95`): adaptedness of versions,
independence of the future increments, and the second moment of an increment.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Strongly measurable random matrices are measurable (for any σ-algebra). -/
theorem measurable_of_stronglyMeasurable_matrix {m : MeasurableSpace Ω}
    {f : Ω → Matrix (Fin d) (Fin d) ℝ} (h : StronglyMeasurable[m] f) : Measurable[m] f := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  exact h.measurable

/-- A measurable version of a matrix adapted to the augmented past of `G` is adapted. -/
theorem stronglyMeasurable_augmentedFiltration_of_ae_eq (hG : ∀ t, Measurable (G t)) {t : ℝ≥0}
    {Y F : Ω → Matrix (Fin d) (Fin d) ℝ} (hY : Measurable Y)
    (hF : Measurable[augmentedFiltration P G hG t] F) (h : Y =ᵐ[P] F) :
    StronglyMeasurable[augmentedFiltration P G hG t] Y := by
  have h1 := measurable_sup_nullSets_of_ae_eq (P := P) ((augmentedFiltration P G hG).le t) hY hF h
  have e : augmentedFiltration P G hG t ⊔
      MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0} = augmentedFiltration P G hG t := by
    change ((_ ⊔ _) ⊔ _) = _ ⊔ _
    rw [sup_assoc, sup_idem]
  rw [e] at h1
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  exact h1.stronglyMeasurable

/-- The increments of `β G` after `s` are independent of the augmented past of `G` at `s`. -/
theorem indep_increment_augmentedFiltration (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {s t : ℝ≥0}
    (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => β • G t ω - β • G s ω) inferInstance)
      (augmentedFiltration P G hG.measurable s) P := by
  refine indep_of_indep_of_le_left (hG.indep_shift s) (le_iSup_of_le (t - s) ?_)
  have hφ : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => β • M) := measurable_id.const_smul β
  have e : (fun ω => β • G t ω - β • G s ω) =
      (fun M : Matrix (Fin d) (Fin d) ℝ => β • M) ∘ (fun ω => G (s + (t - s)) ω - G s ω) := by
    funext ω
    simp [add_tsub_cancel_of_le hst, smul_sub]
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hφ.comap_le

/-- The second moment of an increment of `β G`: `E[(Δ)²] = (b - a) β² h(𝖢) · Id`. -/
theorem integral_increment_sq (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) [IsProbabilityMeasure P]
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {a b : ℝ≥0} (hab : a ≤ b) (i k : Fin d) :
    ∫ ω, ((β • G b ω - β • G a ω) * (β • G b ω - β • G a ω)) i k ∂P =
      ((b : ℝ) - a) * (β ^ 2 * tensorH σS2 σΩ2 * (1 : Matrix (Fin d) (Fin d) ℝ) i k) := by
  have hs' : ((b - a : ℝ≥0) : ℝ) = (b : ℝ) - a := NNReal.coe_sub hab
  have hcov : HasCov P (fun ω => G b ω - G a ω)
      (isoTensor d (((b - a : ℝ≥0) : ℝ) * σS2) (((b - a : ℝ≥0) : ℝ) * σΩ2)) := by
    have h := (hG.shift a).cov (b - a)
    simp only [add_tsub_cancel_of_le hab] at h
    convert h using 1
    funext i j k l
    simp only [isoTensor, lambdaS, lambdaOmega, div_eq_mul_inv]
    ring
  have h1 := (moments_of_hasCov_isoTensor hd (mul_nonneg (NNReal.coe_nonneg _) hS)
    (mul_nonneg (NNReal.coe_nonneg _) hΩ) hcov).1
  have e : ∀ ω, ((β • G b ω - β • G a ω) * (β • G b ω - β • G a ω)) i k =
      β ^ 2 * ((G b ω - G a ω) * (G b ω - G a ω)) i k := fun ω => by
    rw [← smul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul,
      sq]
  simp only [e, integral_const_mul]
  change _ * (matrixIntegral P (fun ω => (G b ω - G a ω) * (G b ω - G a ω))) i k = _
  rw [h1, Matrix.smul_apply, smul_eq_mul]
  simp only [tensorH, hs']
  ring

end MatrixChaos
