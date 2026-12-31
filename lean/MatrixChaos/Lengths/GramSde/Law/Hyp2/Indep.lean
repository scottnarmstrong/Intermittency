module

public import MatrixChaos.Lengths.GramSde.Law.Hyp.Incr
public import MatrixChaos.Lengths.GramSde.Law.Hyp2.Pair
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Triadic.Mart.Mean
import MatrixChaos.Lengths.GramSde.Chain.Conj
import MatrixChaos.Lengths.GramSde.Law.Hyp.Diff

/-! # `R - R^E` is independent of the past

`sections/06-pf-brownian.tex:47`. With `O` the frame of `𝐇_s`, `Ξ = 𝐇^{(s)}_δ`,
`D = β(G_{s+δ} - G_s)` and `a = e^{-κδ}`, `R - R^E = Oᵗ U O` for `U = a ΞᵗΞ - φ⁻¹ exp(D + Dᵗ)`. The
pair `(Ξ, D)` is independent of the augmented past at `s` (it is measurable for the augmented future
σ-algebra of the shifted driver) and its law is invariant under orthogonal conjugation
(`identDistrib_conj_leftBrownian_pair`), hence so is `U`'s; `indep_identDistrib_conj` finishes.
-/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- `(A, B) ↦ a AᵗA - φ⁻¹ exp(B + Bᵗ)`. -/
private noncomputable def gramDiffMap (a φ : ℝ) (z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  a • (z.1ᵀ * z.1) - φ⁻¹ • exp (z.2 + z.2ᵀ)

private theorem continuous_gramDiffMap (a φ : ℝ) : Continuous (gramDiffMap (d := d) a φ) := by
  have := Triadic.continuous_matrixExp (d := d)
  unfold gramDiffMap
  fun_prop

private theorem gramDiffMap_conj (a φ : ℝ) {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ orthogonalGroup (Fin d) ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    gramDiffMap a φ (R * A * Rᵀ, R * B * Rᵀ) = R * gramDiffMap a φ (A, B) * Rᵀ := by
  have hRt := (mem_orthogonalGroup_iff' (Fin d) ℝ).1 hR
  have hA : (R * A * Rᵀ)ᵀ * (R * A * Rᵀ) = R * (Aᵀ * A) * Rᵀ := by
    have : (R * A * Rᵀ)ᵀ * (R * A * Rᵀ) = R * Aᵀ * (Rᵀ * R) * A * Rᵀ := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [this, hRt]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hE : exp (R * B * Rᵀ + (R * B * Rᵀ)ᵀ) = R * exp (B + Bᵀ) * Rᵀ := by
    rw [← Triadic.matrixExp_orthogonalConj hR]
    congr 1
    simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  simp only [gramDiffMap, hA, hE, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

private theorem gramIncr_sub_comp_eq (hG : IsSlBrownian P G σS2 σΩ2) (β φ : ℝ) (s δ : ℝ≥0) (ω : Ω) :
    gramIncr hG β s δ ω - gramCompIncr hG β φ s δ ω = (gramFrameAt hG β s ω)ᵀ *
      gramDiffMap (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * δ))) φ
        (leftBrownian (hG.shift s) β δ ω, β • (G (s + δ) ω - G s ω)) * gramFrameAt hG β s ω := by
  have ho' := (mem_orthogonalGroup_iff' (Fin d) ℝ).1 (gramFrameAt_mem hG β s ω)
  have hR : gramIncr hG β s δ ω = (gramFrameAt hG β s ω)ᵀ *
      (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * δ)) •
        ((leftBrownian (hG.shift s) β δ ω)ᵀ * leftBrownian (hG.shift s) β δ ω)) *
      gramFrameAt hG β s ω := by
    have h1 := sub_eq_iff_eq_add.1 (gramIncr_sub_one_eq hG β s δ ω)
    rw [h1]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ho']
    abel
  rw [hR, gramCompIncr, gramT, gramDiffMap, gramDS_add_transpose]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

private theorem measurable_gramDiffMap_comp {m : MeasurableSpace Ω} (a φ : ℝ)
    {A B : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable[m] A) (hB : Measurable[m] B) :
    Measurable[m] fun ω => gramDiffMap a φ (A ω, B ω) := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  exact (continuous_gramDiffMap a φ).measurable.comp (hA.prodMk hB)

/-- **hU₂i.**  `R - R^E` is independent of the augmented past of the driver at `s`. -/
theorem indep_gramIncr_sub_comp (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β φ : ℝ) (s δ : ℝ≥0) :
    Indep (MeasurableSpace.comap
      (fun ω => gramIncr hG β s δ ω - gramCompIncr hG β φ s δ ω) inferInstance)
      (augmentedFiltration P G hG.measurable s) P := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  set a := Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * δ))
  have hD : Measurable[augmentedFiltration P _ (hG.shift s).measurable δ] fun ω =>
      β • (G (s + δ) ω - G s ω) :=
    (Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le δ le_rfl le_rfl))
      : Measurable[augmentedFiltration P _ (hG.shift s).measurable δ] fun ω =>
        G (s + δ) ω - G s ω).const_smul β
  have hU := measurable_gramDiffMap_comp a φ
    (measurable_leftBrownian_augmentedFiltration (hG.shift s) β δ) hD
  have hle : augmentedFiltration P _ (hG.shift s).measurable δ ≤
      (⨆ u, MeasurableSpace.comap (fun ω => G (s + u) ω - G s ω) inferInstance) ⊔
        MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0} :=
    sup_le_sup_right (iSup₂_le fun u _ => le_iSup _ u) _
  have hind : Indep (MeasurableSpace.comap (fun ω => gramDiffMap a φ
      (leftBrownian (hG.shift s) β δ ω, β • (G (s + δ) ω - G s ω))) inferInstance)
      (augmentedFiltration P G hG.measurable s) P := indep_of_indep_of_le_left (Indep.sup_nullSets (hG.indep_shift s).symm).symm
    (hU.mono hle le_rfl).comap_le
  have hlaw {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ orthogonalGroup (Fin d) ℝ) :
      IdentDistrib (fun ω => R * gramDiffMap a φ (leftBrownian (hG.shift s) β δ ω,
        β • (G (s + δ) ω - G s ω)) * Rᵀ) (fun ω => gramDiffMap a φ
        (leftBrownian (hG.shift s) β δ ω, β • (G (s + δ) ω - G s ω))) P P := by
    have H := identDistrib_conj_leftBrownian_pair hd (hG.shift s) β δ hR
    simp only [add_zero, sub_self, sub_zero] at H
    have H' := H.comp (continuous_gramDiffMap a φ).measurable
    simpa only [Function.comp_def, gramDiffMap_conj a φ hR] using H'
  have key := (indep_identDistrib_conj ((augmentedFiltration P G hG.measurable).le s)
    (hU.mono ((augmentedFiltration P _ (hG.shift s).measurable).le δ) le_rfl)
    ((measurable_gramFrame _).comp (measurable_leftBrownian_augmentedFiltration hG β s))
    (gramFrameAt_mem hG β s) hind fun _ hR => hlaw hR).1
  rw [funext (gramIncr_sub_comp_eq hG β φ s δ)]
  exact key

end MatrixChaos
