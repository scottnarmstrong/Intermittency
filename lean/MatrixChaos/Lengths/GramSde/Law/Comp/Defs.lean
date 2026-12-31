module

public import MatrixChaos.Lengths.GramSde.Chain.Step
public import MatrixChaos.Lengths.GramSde.Eq.Sym
import MatrixChaos.Lengths.GramSde.Eq.Orth
import MatrixChaos.Lengths.GramSde.Stilde.Close
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Triadic.Mart.Mean

/-! # The comparator increments of the Gram chain

`sections/06-pf-brownian.tex:47`. For `ΔS = Sym(G_{s+δ} - G_s)` and the frame `O` of `𝐇_s` put
`T(A) = exp(2βA)/φ`, `R^E = Oᵗ T(ΔS) O = T(Σ)` and `Σ = Oᵗ ΔS O`. The rotated increment `Σ` is
independent of the augmented past at `s` and has the law of `ΔS`, which depends only on `σ_S²`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The comparator map `T(A) = exp(2βA)/φ`. -/
@[expose] noncomputable def gramT (β φ : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  φ⁻¹ • exp ((2 * β) • A)

/-- The symmetrized increment `ΔS = Sym(G_{s+δ} - G_s)`. -/
@[expose] noncomputable def gramDS (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (s δ : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  gramSym (fun u ω => G (s + u) ω - G s ω) δ ω

/-- The frame `O` of `𝐇_s`, the one of `gramIncr`. -/
@[expose] noncomputable def gramFrameAt (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  gramFrame (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * s))) (leftBrownian hG β s ω)

/-- The rotated increment `Σ = Oᵗ ΔS O`. -/
@[expose] noncomputable def gramRot (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s δ : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  (gramFrameAt hG β s ω)ᵀ * gramDS G s δ ω * gramFrameAt hG β s ω

/-- The comparator increment `R^E = Oᵗ T(ΔS) O`. -/
@[expose] noncomputable def gramCompIncr (hG : IsSlBrownian P G σS2 σΩ2) (β φ : ℝ) (s δ : ℝ≥0)
    (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  (gramFrameAt hG β s ω)ᵀ * gramT β φ (gramDS G s δ ω) * gramFrameAt hG β s ω

theorem continuous_gramT (β φ : ℝ) : Continuous (gramT (d := d) β φ) := by
  have := Triadic.continuous_matrixExp (d := d)
  unfold gramT
  fun_prop

theorem measurable_gramT (β φ : ℝ) : Measurable (gramT (d := d) β φ) := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  exact (continuous_gramT β φ).measurable

theorem gramFrameAt_mem (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s : ℝ≥0) (ω : Ω) :
    gramFrameAt hG β s ω ∈ orthogonalGroup (Fin d) ℝ :=
  gramFrame_mem (Real.exp_pos _) _

/-- `R^E = T(Σ)`: the comparator increment is `T` of the rotated increment. -/
theorem gramCompIncr_eq (hG : IsSlBrownian P G σS2 σΩ2) (β φ : ℝ) (s δ : ℝ≥0) (ω : Ω) :
    gramCompIncr hG β φ s δ ω = gramT β φ (gramRot hG β s δ ω) := by
  have hR : (gramFrameAt hG β s ω)ᵀ ∈ orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
    exact (mem_orthogonalGroup_iff' (Fin d) ℝ).1 (gramFrameAt_mem hG β s ω)
  have h := Triadic.matrixExp_orthogonalConj (A := (2 * β) • gramDS G s δ ω) hR
  simp only [transpose_transpose] at h
  have e : (2 * β) • ((gramFrameAt hG β s ω)ᵀ * gramDS G s δ ω * gramFrameAt hG β s ω) =
      (gramFrameAt hG β s ω)ᵀ * ((2 * β) • gramDS G s δ ω) * gramFrameAt hG β s ω := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [gramCompIncr, gramT, gramT, gramRot, e, h]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

theorem measurable_gramDS {m : MeasurableSpace Ω} {s δ : ℝ≥0} (h1 : Measurable[m] (G (s + δ)))
    (h0 : Measurable[m] (G s)) : Measurable[m] (gramDS G s δ) := by
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hc : Continuous fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      (1 / 2 : ℝ) • ((p.1 - p.2) + (p.1 - p.2)ᵀ) :=
    by fun_prop
  exact hc.measurable.comp (h1.prodMk h0)

omit [IsProbabilityMeasure P] in
theorem indep_gramDS (hG : IsSlBrownian P G σS2 σΩ2) (s δ : ℝ≥0) :
    Indep (MeasurableSpace.comap (gramDS G s δ) inferInstance)
      (augmentedFiltration P G hG.measurable s) P := by
  refine indep_of_indep_of_le_left (hG.indep_shift s) (le_trans ?_ (le_iSup _ δ))
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hD : Measurable fun ω => G (s + δ) ω - G s ω :=
    (hG.measurable _).fun_sub (hG.measurable _)
  have : OpensMeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin d → Fin d → ℝ))
  have hc : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => (1 / 2 : ℝ) • (M + Mᵀ) :=
    by fun_prop
  have h := MeasurableSpace.comap_mono (g := fun ω => G (s + δ) ω - G s ω) hc.measurable.comap_le
  rw [MeasurableSpace.comap_comp] at h
  exact h

omit [IsProbabilityMeasure P] in
theorem identDistrib_conj_gramDS (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (s δ : ℝ≥0)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ orthogonalGroup (Fin d) ℝ) :
    IdentDistrib (fun ω => R * gramDS G s δ ω * Rᵀ) (gramDS G s δ) P P := by
  have hS := isSlBrownian_gramSym (hG.shift s)
  exact ((hS.conj hd hR).identDistrib_fdd hS (fun _ : Fin 1 => δ)).comp (measurable_pi_apply 0)

omit [IsProbabilityMeasure P] in
/-- The symmetrized increments have a law depending only on `σ_S²` and `δ`. -/
theorem identDistrib_gramDS {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ} {σΩ2' : ℝ} (hG : IsSlBrownian P G σS2 σΩ2)
    (hG' : IsSlBrownian P' G' σS2 σΩ2') (s s' δ : ℝ≥0) :
    IdentDistrib (gramDS G s δ) (gramDS G' s' δ) P P' :=
  ((isSlBrownian_gramSym (hG.shift s)).identDistrib_fdd (isSlBrownian_gramSym (hG'.shift s'))
    (fun _ : Fin 1 => δ)).comp (measurable_pi_apply 0)

/-- `Σ = Oᵗ ΔS O` is independent of the augmented past at `s` and has the law of `ΔS`. -/
theorem gramRot_indep_identDistrib (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    (s δ : ℝ≥0) :
    Indep (MeasurableSpace.comap (gramRot hG β s δ) inferInstance)
      (augmentedFiltration P G hG.measurable s) P ∧
      IdentDistrib (gramRot hG β s δ) (gramDS G s δ) P P :=
  indep_identDistrib_conj ((augmentedFiltration P G hG.measurable).le s)
    (measurable_gramDS (hG.measurable _) (hG.measurable _))
    ((measurable_gramFrame _).comp (measurable_leftBrownian_augmentedFiltration hG β s))
    (gramFrameAt_mem hG β s) (indep_gramDS hG s δ) fun _ hR => identDistrib_conj_gramDS hd hG s δ hR

end MatrixChaos
