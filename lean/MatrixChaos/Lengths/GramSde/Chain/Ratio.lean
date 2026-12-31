module

public import MatrixChaos.Lengths.GramSde.Chain.Conj
public import MatrixChaos.Lengths.GramSde.Chain.Frame

/-! # The increment of the Gram matrix across one step

`sections/06-pf-brownian.tex:47`. For a `𝒢`-measurable `H`, a matrix `Ξ` independent of `𝒢` with an
orthogonally invariant law, and `O = gramFrame a H`, put `Y = Oᵗ Ξ O` and `R = b · YᵗY`. Then
`(a b)(ΞH)ᵗ(ΞH) = √Q R √Q` with `Q = a HᵗH`, and `R` is independent of `𝒢` with the law of `b ΞᵗΞ`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder

namespace MatrixChaos

variable {d : ℕ}

/-- `R = b · YᵗY` with `Y = Oᵗ Ξ O` and `O = gramFrame a H` (`R_E` of the tree argument). -/
@[expose] noncomputable def gramRatio (a b : ℝ) (H Ξ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  b • ((((gramFrame a H)ᵀ * Ξ * gramFrame a H))ᵀ * ((gramFrame a H)ᵀ * Ξ * gramFrame a H))

/-- `(a b)(ΞH)ᵗ(ΞH) = √Q · R · √Q` with `Q = a HᵗH`. -/
theorem gramRatio_factor {a : ℝ} (b : ℝ) (ha : 0 < a) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.det ≠ 0) (Ξ : Matrix (Fin d) (Fin d) ℝ) :
    (a * b) • ((Ξ * H)ᵀ * (Ξ * H)) =
      CFC.sqrt (a • (Hᵀ * H)) * gramRatio a b H Ξ * CFC.sqrt (a • (Hᵀ * H)) := by
  have ho := (mem_orthogonalGroup_iff (Fin d) ℝ).1 (gramFrame_mem ha H)
  have e : (a * b) • ((Ξ * H)ᵀ * (Ξ * H)) = b • (a • (Hᵀ * (Ξᵀ * Ξ) * H)) := by
    rw [mul_comm, mul_smul, transpose_mul]
    simp only [Matrix.mul_assoc]
  have key : ((gramFrame a H)ᵀ * Ξ * gramFrame a H)ᵀ * ((gramFrame a H)ᵀ * Ξ * gramFrame a H) =
      (gramFrame a H)ᵀ * (Ξᵀ * Ξ) * gramFrame a H := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gramFrame a H) (gramFrame a H)ᵀ, ho, Matrix.one_mul]
  rw [e, gramFrame_factor ha hH, gramRatio, key]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- The map `M ↦ b MᵗM` is measurable. -/
theorem measurable_smul_transpose_mul (b : ℝ) :
    Measurable fun M : Matrix (Fin d) (Fin d) ℝ => b • (Mᵀ * M) := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  exact ((continuous_id.matrix_transpose.matrix_mul continuous_id).measurable).const_smul b

/-- `R = b YᵗY` is independent of `𝒢` and has the law of `b ΞᵗΞ`. -/
theorem indep_identDistrib_gramRatio {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {H Ξ : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : Measurable Ξ) (hH : Measurable[𝒢] H) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (hind : Indep (MeasurableSpace.comap Ξ inferInstance) 𝒢 P)
    (hlaw : ∀ R ∈ orthogonalGroup (Fin d) ℝ, IdentDistrib (fun ω => R * Ξ ω * Rᵀ) Ξ P P) :
    Indep (MeasurableSpace.comap (fun ω => gramRatio a b (H ω) (Ξ ω)) inferInstance) 𝒢 P ∧
      IdentDistrib (fun ω => gramRatio a b (H ω) (Ξ ω)) (fun ω => b • ((Ξ ω)ᵀ * Ξ ω)) P P := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have hO : Measurable[𝒢] fun ω => gramFrame a (H ω) := (measurable_gramFrame a).comp hH
  obtain ⟨hI, hD⟩ := indep_identDistrib_conj h𝒢 hΞ hO (fun ω => gramFrame_mem ha _) hind hlaw
  have hφ := measurable_smul_transpose_mul (d := d) b
  refine ⟨indep_of_indep_of_le_left hI ?_, hD.comp hφ⟩
  have h := MeasurableSpace.comap_mono (g := fun ω => (gramFrame a (H ω))ᵀ * Ξ ω * gramFrame a (H ω))
    hφ.comap_le
  rw [MeasurableSpace.comap_comp] at h
  exact h

end MatrixChaos
